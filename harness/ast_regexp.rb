# frozen_string_literal: true

# 文字列から作る正規表現（`Regexp.new`・式展開のある `/…#{x}…/`）の読み方（docs/decisions/2026-12-24-module-body.md。ast.rb が読み込む）。信頼する基盤。
#
# どちらもリテラルと同じ内部のメソッド `%regexp` にする。受け手の文字列は動かすときに決まるので、読めない書き方（RegexpError になるものを含む）は
# 意味論の対象外で止まる。
module SpinelAst
  REGEXP_CONSTS = { IGNORECASE: 1, EXTENDED: 2, MULTILINE: 4 }.freeze

  module_function

  def regexp_class?(node) = node.is_a?(Prism::ConstantReadNode) && node.name == :Regexp && !@class_names.include?("Regexp")

  # `Regexp::IGNORECASE` など（ほかの定数なら nil）
  def regexp_const(node)
    { t: "int", v: REGEXP_CONSTS[node.name].to_s } if regexp_class?(node.parent) && REGEXP_CONSTS.key?(node.name)
  end

  # `Regexp.new(s)`・`Regexp.new(s, オプション)`
  def regexp_new(node, args)
    raise Unsupported, "Regexp.new with a block (#{loc(node)})" if node.block
    raise Unsupported, "Regexp.new with #{args.size} arguments (#{loc(node)})" unless [1, 2].include?(args.size)

    regexp_of(args[0], regexp_options(node.arguments.arguments[1], args[1]))
  end

  # `"i"` のような書いた文字列・true・false・nil は数に直す。ほかの式は、Integer でなければ意味論の対象外で止まる
  def regexp_options(node, json)
    case node
    when nil, Prism::NilNode, Prism::FalseNode then { t: "int", v: "0" }
    when Prism::TrueNode then { t: "int", v: "1" }
    when Prism::StringNode
      raise Unsupported, "Regexp.new with the option #{node.slice} (#{loc(node)})" unless node.unescaped.match?(/\A[imx]*\z/)

      { t: "int", v: { "i" => 1, "x" => 2, "m" => 4 }.sum { |c, n| node.unescaped.include?(c) ? n : 0 }.to_s }
    else json
    end
  end

  def regexp_of(source, options) = { t: "send", recv: source, name: "%regexp", args: [options] }

  # `/…#{x}…/`。x が Regexp だと番地つきの表示になるので、意味論の対象外で止まる
  def regexp_interp(node)
    bad = REGEXP_FLAGS.find { node.send(_1) }
    raise Unsupported, "regexp option or encoding #{bad} (#{loc(node)})" if bad

    regexp_of({ t: "interp", parts: node.parts.map { |part| interp_part(part) } }, { t: "int", v: regexp_flag_bits(node).to_s })
  end

  def regexp_flag_bits(node) = (node.ignore_case? ? 1 : 0) + (node.extended? ? 2 : 0) + (node.multi_line? ? 4 : 0)
end
