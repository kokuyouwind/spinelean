# frozen_string_literal: true

module SourceRewrite
  # `Range.new(a, b)` を `((a)..(b))` に、`Range.new(a, b, true)` を `((a)...(b))` にする
  # （docs/decisions/2026-12-25-range-walk.md）。
  class RangeNewPass < Pass
    private

    def plan
      news = @nodes.grep(Prism::CallNode).select { |n| n.name == :new && range?(n.receiver) && !n.safe_navigation? }
      return if news.empty? || redefined?

      news.each do |n|
        as = n.arguments&.arguments.to_a
        next if n.block || !as.size.between?(2, 3) || as.any? { |a| !a.is_a?(Prism::Node) || a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) } || heredocs_in?(n)
        next unless as[2].nil? || [Prism::TrueNode, Prism::FalseNode, Prism::NilNode].any? { |k| as[2].is_a?(k) }

        @edits[n] = -> { "((#{one_line(text(as[0]))})#{as[2].is_a?(Prism::TrueNode) ? "..." : ".."}(#{one_line(text(as[1]))}))".b }
      end
    end

    def range?(n) = (n.is_a?(Prism::ConstantReadNode) && n.name == :Range) || (n.is_a?(Prism::ConstantPathNode) && n.parent.nil? && n.name == :Range)

    OWNERS = %i[Range Class Module Object Kernel BasicObject].freeze

    # Range や Class の new・initialize を定義し直していないこと
    def redefined?
      return true if code.match?(/\bRange\s*\.\s*(?:extend|prepend|singleton_class|define_singleton_method|\w+_e(?:val|xec))\b/n)

      @nodes.of(Prism::DefNode, Prism::AliasMethodNode, Prism::CallNode, Prism::ConstantWriteNode, Prism::ClassNode).any? do |n|
        case n
        when Prism::DefNode then %i[new initialize].include?(n.name) && (range?(n.receiver) || inside_owner?(n))
        when Prism::AliasMethodNode then n.new_name.is_a?(Prism::SymbolNode) && %w[new initialize].include?(n.new_name.unescaped) && inside_owner?(n)
        when Prism::CallNode then %i[extend prepend define_method define_singleton_method alias_method].include?(n.name) && n.receiver.nil? && inside_owner?(n)
        when Prism::ConstantWriteNode then n.name == :Range
        when Prism::ClassNode then n.name == :Range && n.constant_path.is_a?(Prism::ConstantReadNode) && !@parent[@parent[n]].is_a?(Prism::ProgramNode)
        end
      end
    end

    def inside_owner?(n)
      c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)
      c.nil? || OWNERS.include?(c.name)
    end
  end
end
