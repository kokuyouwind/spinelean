# frozen_string_literal: true

module SourceRewrite
  # 作ってすぐに待つ `Thread.new { … }` の見分け方（docs/decisions/2026-12-24-thread.md の :now）。待つ側は止まっているので、1本のプログラムと同じ順に動く。
  # ThreadPass のほかに、FilePass（docs/decisions/2026-12-30-file-thread-block-stops.md）が使う。
  module AwaitedThreads
    STARTS = %i[new start fork].freeze

    private

    def arguments(n) = n.arguments&.arguments || []

    def thread_const?(n) = n.is_a?(Prism::ConstantReadNode) && n.name == :Thread

    def thread?(n) = n.is_a?(Prism::CallNode) && STARTS.include?(n.name) && thread_const?(n.receiver)

    def waits?(n) = n.is_a?(Prism::CallNode) && %i[join value].include?(n.name) && n.arguments.nil? && n.block.nil? && !n.safe_navigation?

    def at_once?(n)
      up = @parent[n]
      return true if waits?(up) && up.receiver.equal?(n)
      return false unless up.is_a?(Prism::LocalVariableWriteNode) && (list = @parent[up]).is_a?(Prism::StatementsNode)

      # t が本体の中で見えると、代入が済んだかどうかで変わる
      following = list.body[list.body.index { |s| s.equal?(up) } + 1]
      first = following && first_step(following)
      waits?(first) && first.receiver.is_a?(Prism::LocalVariableReadNode) && first.receiver.name == up.name && first.receiver.depth == up.depth &&
        n.block && descendants(n.block).none? { |x| x.respond_to?(:name) && x.name == up.name && x.class.name.include?("LocalVariable") }
    end

    # n を動かすとき、いちばん先に動く `t.join`・`t.value`
    def first_step(n)
      return n if waits?(n) && n.receiver.is_a?(Prism::LocalVariableReadNode)

      case n
      when Prism::CallNode then n.receiver ? first_step(n.receiver) : (arguments(n)[0] && first_step(arguments(n)[0]))
      when Prism::LocalVariableWriteNode, Prism::InstanceVariableWriteNode then first_step(n.value)
      when Prism::ArrayNode then n.elements[0] && first_step(n.elements[0])
      when Prism::ParenthesesNode, Prism::BeginNode
        s = n.is_a?(Prism::BeginNode) ? n.statements : n.body
        s.is_a?(Prism::StatementsNode) ? first_step(s.body[0]) : nil
      when Prism::RescueModifierNode then first_step(n.expression)
      when Prism::InterpolatedStringNode
        part = n.parts.find { |x| !x.is_a?(Prism::StringNode) }
        part.is_a?(Prism::EmbeddedStatementsNode) && part.statements ? first_step(part.statements.body[0]) : nil
      end
    end

    # ファイルの Thread の使い方が、すぐに待つ `Thread.new { … }` だけか
    def awaited_only?
      @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::ConstantWriteNode).all? do |n|
        next true unless n.name == :Thread

        n.is_a?(Prism::ConstantReadNode) && thread?(up = @parent[n]) && n.equal?(up.receiver) && up.block.is_a?(Prism::BlockNode) && at_once?(up)
      end
    end
  end
end
