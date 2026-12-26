# frozen_string_literal: true

require "prism"

# 式の値が Regexp かもしれないかを、文面だけから見る（docs/decisions/2026-12-24-last-match.md）。
# harness/ast.rb が、`$~` を読むメソッドの中の `x[k]` などを断るのと、harness/source_rewrite_last_match.rb が書き換えるのに、同じものを使う
class RegexpValues
  # 正規表現を渡しても、値としてしまわない組み込みのメソッド
  TAKERS = %i[[] []= slice slice! partition rpartition byteindex byterindex index rindex start_with? === match match? split
              sub gsub sub! gsub! scan =~ !~ grep grep_v].freeze
  # 値が Regexp にならない、組み込みのメソッド
  FIXED_CALLS = %i[+ - * / % size length b to_i to_s to_sym succ pred begin downcase upcase strip has_key? key?].freeze
  LITERALS = [Prism::IntegerNode, Prism::FloatNode, Prism::RationalNode, Prism::StringNode, Prism::InterpolatedStringNode, Prism::SymbolNode, Prism::InterpolatedSymbolNode,
              Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::RangeNode, Prism::ArrayNode, Prism::HashNode, Prism::KeywordHashNode, Prism::LambdaNode].freeze

  def self.regexp?(e) = e.is_a?(Prism::RegularExpressionNode) || e.is_a?(Prism::InterpolatedRegularExpressionNode)

  def initialize(root)
    @flows = false
    @constants = []
    @methods = []
    stack = [[root, nil, nil]]
    while (n, up, above = stack.pop)
      @flows ||= stored?(n, up, above)
      case n
      when Prism::ConstantWriteNode, Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode, Prism::ConstantOperatorWriteNode, Prism::ConstantTargetNode then @constants << n.name
      when Prism::DefNode then @methods << n.name
      end
      n.compact_child_nodes.each { |c| stack << [c, n, up] }
    end
  end

  # Regexp の値が、変数や配列に入りうるプログラムか
  attr_reader :flows

  def maybe?(e)
    return true if self.class.regexp?(e)
    return false if !@flows || LITERALS.any? { e.is_a?(_1) }

    case e
    when Prism::ConstantReadNode then @constants.include?(e.name)
    when Prism::ParenthesesNode then !(e.body.is_a?(Prism::StatementsNode) && e.body.body.size == 1 && !maybe?(e.body.body[0]))
    when Prism::CallNode then !(FIXED_CALLS.include?(e.name) && e.receiver && !@methods.include?(e.name))
    else true
    end
  end

  private

  # `s[/x/]` や `when /x/` に直接書いたものは、しまわれない
  def stored?(n, up, above)
    return true if n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Regexp && n.name != :===
    return false unless self.class.regexp?(n)
    return false if up.is_a?(Prism::WhenNode) || up.is_a?(Prism::MatchWriteNode)
    return !(TAKERS.include?(up.name) || up.name == :source) if up.is_a?(Prism::CallNode)

    # `__sr_lm_…` は、下のメソッドを呼ぶだけの関数（source_rewrite_last_match.rb）
    !(up.is_a?(Prism::ArgumentsNode) && above.is_a?(Prism::CallNode) && (TAKERS.include?(above.name) || above.name.start_with?("__sr_lm_")))
  end
end
