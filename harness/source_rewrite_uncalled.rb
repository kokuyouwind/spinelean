# frozen_string_literal: true

module SourceRewrite
  # `class Object` か `module Kernel` で定義し直しただけで、このファイルのどこにも呼び出しのない `raise`・`Array` など（もともと private な
  # 関数）と、`class Module`・`class Class` に足しただけの、組み込みにない名前のメソッドの def を消す（docs/decisions/2026-12-30-reopen-and-conversion-stops.md）。組み込みのメソッドは、Kernel の関数を、定義し直した
  # ものに向けては呼ばない。ほかの段が足す `raise(…)` は組み込みのほうを呼ぶつもりで書いてあるので、残すと別のものを呼んでしまう。
  #
  #   class Object; private def raise(*a) = :own; end      class Object; end
  class UncalledPass < Pass
    # 名前や定義の場所が見えるもの
    SEEN = /\b(?:\w*methods|\w*method_defined\?|instance_method|public_instance_method|methods|method_added|undef|undef_method|remove_method|refine|using|eval|instance_eval|class_eval|module_eval|binding|TracePoint|set_trace_func|ObjectSpace|protected|public|module_function|alias|alias_method|super|method_missing|respond_to_missing\?)(?!\w)/n
    # 引数が名前になる呼び出し。名前が文面にないと、消す def に届きうる
    BY_NAME = %i[send __send__ public_send method public_method respond_to? to_proc instance_method define_method].freeze
    # Ruby が自分からは呼ばないとわかっている関数。`require`・`warn`・`pp` などは、Ruby で書いた部分が呼ぶ
    FUNCTIONS = %i[raise fail catch throw loop puts print p printf format sprintf rand srand sleep gets Integer Float String Array Hash Rational Complex lambda proc abort exit at_exit].freeze

    private

    def plan
      ds = @nodes.grep(Prism::DefNode).select { |d| kernel_function?(d) }
      return if ds.empty?

      # 動かない def の中の `public` などは、何も変えない
      ds.select! { |d| code.scan(/(?<![\w@$])#{d.name}(?![\w])/n).size == 1 }
      return if ds.reduce(code) { |text, d| text.sub(d.slice.b) { "" } }.match?(SEEN)
      # `inject(:raise)` のような、記号で名前を渡す呼び出しは、下の数え方で見つかる
      return if @nodes.grep(Prism::CallNode).any? { |c| BY_NAME.include?(c.name) && !fixed_name?(c) }

      ds.each do |d|
        s = @parent[d].is_a?(Prism::ArgumentsNode) ? @parent[@parent[d]] : d
        @edits[s] = -> { "\n" * s.slice.b.count("\n") }
      end
    end

    # 引数のない `private` の後の def は、消しても並びが変わらない
    def kernel_function?(d)
      up = @parent[d]
      up = @parent[@parent[up]] if up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && c.name == :private && c.receiver.nil? && c.arguments.arguments.size == 1
      k = @parent[up] if up.is_a?(Prism::StatementsNode)
      return false unless (k.is_a?(Prism::ClassNode) || k.is_a?(Prism::ModuleNode)) && %i[Object Kernel Module Class].include?(k.name) && k.constant_path.is_a?(Prism::ConstantReadNode) && @parent[@parent[k]].is_a?(Prism::ProgramNode)

      d.receiver.nil? && (%i[Module Class].include?(k.name) ? !BUILTIN[d.name] && d.name.match?(/\A[a-z]\w*\z/) : FUNCTIONS.include?(d.name))
    end

    def fixed_name?(c) = (a = c.arguments&.arguments&.first).is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)
  end
end
