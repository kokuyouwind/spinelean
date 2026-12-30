# frozen_string_literal: true

require_relative "source_rewrite_hidden_class"
require_relative "source_rewrite_method_table"

module SourceRewrite
  # トップレベルの `self`（main）を、`to_s` が "main" を返す1つのオブジェクトにする
  # （docs/decisions/2026-12-24-record-class-methods.md）。意味論のトップレベルには self がない。
  #
  #   p self                                p $__sr_main
  #   self.class                            Object
  #   self.block_given?                     block_given?()
  class MainSelfPass < Pass
    include MethodTable
    include HiddenClass

    OBJECT = "Object#{PREFIX}main"
    VALUE = "$#{PREFIX}main"
    # main に聞いても、ふつうのオブジェクトと同じ答えになるもの
    SAME = %i[nil? ! == != equal? is_a? kind_of? to_s inspect frozen? itself].freeze

    # ブロックを、ほかの self で動かすメソッド
    EVALS = %i[class_eval module_eval class_exec module_exec instance_eval instance_exec define_method define_singleton_method refine].freeze

    private

    def plan
      plain_calls
      calls = @edits.dup
      main_values
    rescue GiveUp
      @edits.replace(calls)
    end

    # `self.f(…)` は `f(…)` と同じ。self が何でも同じなので、下の書き換えができないときも置き換える
    def plain_calls
      @nodes.grep(Prism::SelfNode).each do |n|
        c = @parent[n]
        next unless enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).nil? && plain_call?(c, n) && !c.attribute_write? && !c.safe_navigation? && c.name.match?(/\A[a-z_]\w*[?!]?\z/)

        bare = c.arguments.nil? && c.block.nil? && c.opening_loc.nil?
        @edits[c] = -> { render(c.message_loc.start_offset, c.location.end_offset, c.compact_child_nodes - [n]) + (bare ? "()" : "").b }
      end
    end

    def main_values
      selfs = @nodes.grep(Prism::SelfNode).select { |n| !@parent[n].is_a?(Prism::DefNode) && enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).nil? }
      selfs = selfs.reject { |n| plain_call?(@parent[n], n) || record_body?(n) }
      return if selfs.empty? || shown? || code.match?(/\bdup\b|\bclone\b|\binstance_of\?/n) || helpers_redefined?
      raise GiveUp unless selfs.all? { |n| (d = enclosing(n, Prism::DefNode)).nil? || main_only?(d) }
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| other_self?(n) } && selfs.any? { |n| enclosing(n, Prism::BlockNode, Prism::LambdaNode) }
      raise GiveUp if @nodes.of(Prism::ClassNode, Prism::ModuleNode, Prism::UndefNode, Prism::DefNode).any? { |n| reopens_object?(n) }

      used = false
      selfs.each { |n| used = true if value?(n) }
      return unless used

      hide_classes({ OBJECT => "Object" })
      # `self.class` は、いつも Object
      selfs.each { |n| value?(n) }
      @nodes.grep(Prism::InterpolatedStringNode).each { |n| name_main(n) }
      # オブジェクトは、定義のほかの文が動く前に作る（def の中のクラスの名前は、先に作ったものだけを harness/ast.rb が読む）。
      # 同じ文の前に両方を置くときは、後で足すクラスが前に来る
      stmts = @root.statements.body
      before(stmts.find { |s| !quiet?(s) || !s.is_a?(Prism::DefNode) && descendants(s).any? { |n| n.is_a?(Prism::SelfNode) && selfs.include?(n) } } || stmts[-1], "#{VALUE} = #{OBJECT}.new; ")
      before(stmts[0], "class #{OBJECT}; def to_s = \"main\"; def inspect = \"main\"; end; ")
    end

    # Pass#described が書いた `"an instance of #{r.class}#{""}"` は、r が main なら "main"
    def name_main(n)
      lead, value, mark = n.parts
      return unless n.parts.size == 3 && lead.is_a?(Prism::StringNode) && lead.unescaped == "an instance of " && mark.slice == '#{""}' && (c = value.statements&.body&.first).is_a?(Prism::CallNode) && c.name == :class

      @edits[n] = -> { "(#{text(c.receiver)}.is_a?(#{OBJECT}) ? \"main\" : #{inner(n)})" }
    end

    # `Struct.new(…) do … end` の中の self は、作ったクラスか、その値
    def record_body?(n)
      b = enclosing(n, Prism::BlockNode)
      b = enclosing(b, Prism::BlockNode) until b.nil? || record?(@parent[b])
      !b.nil?
    end

    # ブロックを、main でない self で動かす呼び出し
    def other_self?(n)
      return false unless n.is_a?(Prism::CallNode)

      EVALS.include?(n.name) || n.block && { new: %i[Class Module Struct], define: %i[Data] }[n.name]&.include?((n.receiver.name if n.receiver.is_a?(Prism::ConstantReadNode))) && !(n.block.is_a?(Prism::BlockNode) && record?(n))
    end

    # main に聞くメソッドが、ふつうのオブジェクトのものでなくなるファイルか
    def reopens_object?(n)
      case n
      when Prism::ClassNode, Prism::ModuleNode then %i[Object Kernel BasicObject].include?(n.name)
      when Prism::UndefNode then top?(n)
      when Prism::DefNode then (SAME + %i[class]).include?(n.name) && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) && enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil?
      end
    end

    def before(stmt, words)
      old = @edits[stmt] || -> { inner(stmt) }
      @edits[stmt] = -> { words.b + instance_exec(&old) }
    end

    # トップレベルの def の呼び出し
    def plain_call?(up, n) = up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && !SAME.include?(up.name) && @nodes.grep(Prism::DefNode).any? { |d| d.name == up.name && top?(d) }

    # トップレベルの def d の self が、いつも main か。クラスの中からは呼ばない
    def main_only?(d)
      return false unless d.receiver.nil? && top?(d)

      @main ||= {}
      return @main[d.name] if @main.key?(d.name)

      @main[d.name] = true
      @main[d.name] = @nodes.of(Prism::SymbolNode, Prism::StringNode).none? { |n| (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && n.unescaped == d.name.to_s } && @nodes.all? do |n|
        next true unless n.is_a?(Prism::CallNode) && n.name == d.name && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode))
        next false if enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)

        (o = enclosing(n, Prism::DefNode)).nil? || main_only?(o)
      end
    end

    # self を書き換える。オブジェクトの値を使うなら true
    def value?(n)
      up = @parent[n]
      if up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && !SAME.include?(up.name)
        raise GiveUp if up.safe_navigation?

        if up.name == :class && up.arguments.nil?
          @edits[up] = -> { "Object" }
        elsif Kernel.private_method_defined?(up.name)
          @edits[up] = -> { render(up.message_loc.start_offset, up.location.end_offset, up.compact_child_nodes - [n]) + (up.arguments.nil? && up.block.nil? && up.opening_loc.nil? ? "()" : "").b }
        else raise GiveUp
        end
        return false
      end
      raise GiveUp if up.class.name.match?(/::Call\w*Write|::Index|MultiTarget/)

      @edits[n] = -> { VALUE }
      true
    end
  end
end
