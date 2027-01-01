# frozen_string_literal: true

# ast.rb の続き。オブジェクトの番地を含む文字列（`#<C:0x…>`）を値として使うファイルか（信頼する基盤）。
# docs/decisions/2026-12-28-object-methods.md
#
# 使うファイルは、番地の決め方を外の入力（定数 `$%address`。harness/program_input.rb の address）として受け取り、オブジェクトを
# 全部ヒープに置く（`identity_program`）。番地で出力が変わるプログラムは、ほかの番地でも動かして見つける（`other_draws`）。
# 受け取らないファイルでは、番地を含む文字列は値にならず、意味論の対象外で止まる。
module SpinelAst
  # 番地を消すか、番地の前を調べる文字列と正規表現
  ADDRESS_TEXT = /#<|\bObject:|0x(?!\h{1,8}\b)/n
  # 番地の値によらない使い方
  ADDRESS_FREE = %i[start_with? end_with? empty? size length == != =~ is_a? class frozen? include? match? sub gsub encoding].freeze

  module_function

  def address_text?(root)
    text = @growth_source.b
    return false if @class_names.empty? || !(text.match?(ADDRESS_TEXT) || text.match?(/\b(?:to_s|inspect)\s*(?:\.|\[|[!=]=|=~)/n))

    find_nodes(root, Prism::StringNode, Prism::RegularExpressionNode, Prism::CallNode) { |n|
      next n.unescaped.b.match?(ADDRESS_TEXT) && text.include?(n.unescaped.b) unless n.is_a?(Prism::CallNode)

      (ADDRESS_FREE.include?(n.name) || n.name == :[]) && (r = n.receiver).is_a?(Prism::CallNode) && %i[to_s inspect].include?(r.name) && r.arguments.nil?
    }.any?
  end
end
