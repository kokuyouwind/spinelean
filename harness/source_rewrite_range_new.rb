# frozen_string_literal: true

module SourceRewrite
  # `Range.new(a, b)` を `((a)..(b))` に、`Range.new(a, b, true)` を `((a)...(b))` にする
  # （docs/decisions/2026-12-25-range-walk.md）。
  class RangeNewPass < Pass
    private

    def plan
      news = @nodes.select { |n| n.is_a?(Prism::CallNode) && n.name == :new && range?(n.receiver) && !n.safe_navigation? }
      return if news.empty? || redefined?

      news.each do |n|
        as = n.arguments&.arguments.to_a
        next if n.block || !as.size.between?(2, 3) || as.any? { |a| !a.is_a?(Prism::Node) || a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) } || heredocs_in?(n)
        next unless as[2].nil? || [Prism::TrueNode, Prism::FalseNode, Prism::NilNode].any? { |k| as[2].is_a?(k) }

        @edits[n] = -> { "((#{one_line(text(as[0]))})#{as[2].is_a?(Prism::TrueNode) ? "..." : ".."}(#{one_line(text(as[1]))}))".b }
      end
    end

    def range?(n) = (n.is_a?(Prism::ConstantReadNode) && n.name == :Range) || (n.is_a?(Prism::ConstantPathNode) && n.parent.nil? && n.name == :Range)

    # Range や Class の new・initialize を定義し直していないこと
    def redefined?
      @nodes.any? { |n| (n.is_a?(Prism::DefNode) && %i[new initialize].include?(n.name) && %i[Range Class Object Kernel BasicObject].include?(@parent[@parent[@parent[n]]].then { |c| c.respond_to?(:name) ? c.name : nil })) || (n.is_a?(Prism::ConstantWriteNode) && n.name == :Range) || (n.is_a?(Prism::ClassNode) && n.constant_path.is_a?(Prism::ConstantReadNode) && n.name == :Range && @parent[@parent[n]].then { |u| !u.is_a?(Prism::ProgramNode) }) }
    end
  end
end
