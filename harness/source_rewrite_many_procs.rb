# frozen_string_literal: true

require_relative "source_rewrite_packed_procs"

module SourceRewrite
  # 前の段が足したクラスの `to_a` は、このファイルの値の分け方を変えない
  module LateProcs
    private

    def own_to_a? = @nodes.grep(Prism::DefNode).any? { |d| %i[to_ary method_missing respond_to_missing? respond_to?].include?(d.name) && !generated?(d) }
  end

  # ほかの段が足したクラスや、開いた組み込みのクラスのために ProcPass が見送ったファイルで、もう一度使う ProcPass
  class LateProcPass < ProcPass
    include LateProcs
  end

  # ProcPass と PackedProcPass が読めなかった Proc の、必須でない引数（docs/decisions/2026-12-29-block-shapes.md）
  #
  #   proc { |a, b = 1, *r| … }    proc { |*__sr_many1| t = …; a = t[0]; b = …; r = …; … }
  #
  # 値がいくつ来ても1つの配列で受け取る Proc は、意味論がそのまま持つ（MANY）。呼ぶところは変えないので、Proc がどこへ行ってもよい。
  # 組み込みのメソッドに直接書いたブロックと、`yield` で呼ばれるブロックは Proc にならないので、直さない。
  class ManyProcPass < ProcPass
    include Prelude
    include LateProcs
    include MadeHere

    private

    def plan
      @defs = @nodes.grep(Prism::DefNode).group_by(&:name)
      lits = @nodes.of(Prism::BlockNode, Prism::LambdaNode).filter_map { |n| literal(n) }.select { |l| needy?(l) && fits?(l) }
      return if lits.empty? || helpers_redefined? || own_to_a?

      lits.each do |l|
        kept = @edits.dup
        gather(l, :none, nil, :none)
      rescue GiveUp
        @edits = kept
      end
    end

    # 値として動く Proc の本体
    def literal(n)
      return Literal.new(n, true, true) if n.is_a?(Prism::LambdaNode)
      return unless n.is_a?(Prism::BlockNode) && (up = @parent[n])
      return Literal.new(n, up.name == :lambda, true) if proc_maker?(up)

      Literal.new(n, false, true) if up.is_a?(Prism::CallNode) && kept_block?(up)
    end

    # `f { … }` の f が、ブロックを `&b` で受け取るこのファイルのメソッドだけか
    def kept_block?(c)
      return false unless c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode) || !BUILTIN[c.name] || made_here?(c)

      ds = @defs[c.name]
      !ds.nil? && ds.all? { |d| d.parameters&.block&.name } && !code.match?(/\b(?:method_missing|define_method|alias|alias_method)\b/n)
    end

    # `arity` は -1 になる。尋ねるファイルでは、もとの数も -1 のものだけを直す
    def fits?(l)
      return false if l.keyed? || l.shape.block || uneven_keywords?(l.lambda)

      !code.match?(/\barity\b/n) || info_text(l, :arity) == "-1"
    end

    # キーワードの渡し方で、Hash を1つ渡したのとも、何も渡さないのとも違う動きになる呼び出しが、ファイルにあるか。
    # - lambda は、`f.call(*xs, k: 1)` で数が合わないとき、キーワードを数えない数を例外の文に書く
    # - proc は、`f.call([1, 2], **h)` の h が空でも、配列を分けない
    def uneven_keywords?(lambda)
      @uneven ||= {}
      @uneven.fetch(lambda) do
        @uneven[lambda] = @nodes.grep(Prism::ArgumentsNode).any? do |as|
          kh = as.arguments.grep(Prism::KeywordHashNode)[0]
          as.arguments.any?(Prism::ForwardingArgumentsNode) || (kh && (lambda ? as.arguments.any?(Prism::SplatNode) : kh.elements.any?(Prism::AssocSplatNode)))
        end
      end
    end

    # list[0] は引数でなく本体の変数になるので、外に同じ名前の変数があれば別の名前にする（引数なら外の変数を隠す）
    def rest_list(l, name) = assigned(l, name)

    # 引数 list[0] を、組の配列から始める
    def literal_text(node, list, pre)
      many = "#{MANY}#{@counter.n += 1}"
      super(node, ["*#{many}"], ["#{list[0]} = #{many}", *pre])
    end
  end
end
