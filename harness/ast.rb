# frozen_string_literal: true

# Prism の AST を、Lean の意味論（lean/SpinelSem/Syntax.lean）の JSON に変換する。
# サブセットの外の構文は Unsupported を投げる（推測で近いものに置き換えない）。
#
#   ruby harness/ast.rb tests/programs/fact.rb   # JSON を stdout に出す

require "prism"
require "json"

module SpinelAst
  class Unsupported < StandardError; end

  BINOPS = %w[+ - * / % < <= > >= == !=].freeze
  # レシーバつきで読む組み込みメソッド（段階2。docs/decisions/2026-11-30-string.md）
  SENDS = %w[length [] to_s to_i].freeze

  module_function

  def program(source, path = "(source)")
    result = Prism.parse(source, filepath: path)
    raise Unsupported, "parse error: #{result.errors.map(&:message).join('; ')}" unless result.success?

    result.value.statements.body.map { |n| top(n) }
  end

  def top(node)
    case node
    when Prism::DefNode
      raise Unsupported, "def with receiver (#{loc(node)})" if node.receiver
      { t: "def", name: node.name.to_s, params: params(node.parameters), body: body(node.body) }
    else
      { t: "expr", e: expr(node) }
    end
  end

  def params(node)
    return [] if node.nil?
    others = %i[optionals rest posts keywords keyword_rest block].reject do |k|
      v = node.public_send(k)
      v.nil? || (v.respond_to?(:empty?) && v.empty?)
    end
    raise Unsupported, "parameters other than required: #{others.join(', ')} (#{loc(node)})" unless others.empty?
    node.requireds.map do |p|
      raise Unsupported, "destructuring parameter (#{loc(p)})" unless p.is_a?(Prism::RequiredParameterNode)
      p.name.to_s
    end
  end

  # 空の本体は nil、複数の文は seq で右に畳む
  def body(node)
    case node
    when nil then { t: "nil" }
    when Prism::StatementsNode then stmts(node.body)
    else raise Unsupported, "method body #{node.class} (#{loc(node)})"
    end
  end

  def stmts(nodes)
    return { t: "nil" } if nodes.empty?
    nodes[0..-2].reverse.reduce(expr(nodes.last)) { |acc, n| { t: "seq", first: expr(n), second: acc } }
  end

  def expr(node)
    case node
    when Prism::IntegerNode then { t: "int", v: node.value.to_s }
    when Prism::TrueNode then { t: "true" }
    when Prism::FalseNode then { t: "false" }
    when Prism::NilNode then { t: "nil" }
    when Prism::LocalVariableReadNode then { t: "var", name: node.name.to_s }
    when Prism::LocalVariableWriteNode then { t: "assign", name: node.name.to_s, value: expr(node.value) }
    when Prism::ParenthesesNode then node.body.nil? ? { t: "nil" } : body(node.body)
    when Prism::StatementsNode then stmts(node.body)
    when Prism::IfNode then if_node(node)
    when Prism::UnlessNode
      { t: "if", cond: expr(node.predicate), then: else_branch(node.else_clause), else: body(node.statements) }
    when Prism::CallNode then call(node)
    when Prism::WhileNode
      # `begin ... end while c`（本体を先に1回実行する形）は意味が違うので入れない
      raise Unsupported, "begin/end while (#{loc(node)})" if node.begin_modifier?
      { t: "while", cond: expr(node.predicate), body: body(node.statements) }
    when Prism::StringNode then { t: "str", v: string_value(node) }
    when Prism::InterpolatedStringNode
      { t: "interp", parts: node.parts.map { |part| interp_part(part) } }
    else raise Unsupported, "#{node.class} (#{loc(node)})"
    end
  end

  # 意味論が扱う文字列は ASCII（0〜127）だけ。エスケープを展開した後のバイト列で確かめる
  def string_value(node)
    bytes = node.unescaped.b
    raise Unsupported, "non-ASCII string (#{loc(node)})" unless bytes.each_byte.all? { |b| b < 128 }
    bytes.force_encoding(Encoding::UTF_8)
  end

  def interp_part(part)
    case part
    when Prism::StringNode then { t: "str", v: string_value(part) }
    when Prism::InterpolatedStringNode then expr(part) # 隣り合うリテラルの連結 "a" "#{b}"
    when Prism::EmbeddedStatementsNode then part.statements.nil? ? { t: "nil" } : body(part.statements)
    else raise Unsupported, "interpolation part #{part.class} (#{loc(part)})"
    end
  end

  def if_node(node)
    { t: "if", cond: expr(node.predicate), then: body(node.statements), else: else_branch(node.subsequent) }
  end

  def else_branch(node)
    case node
    when nil then { t: "nil" }
    when Prism::ElseNode then body(node.statements)
    when Prism::IfNode then if_node(node) # elsif
    else raise Unsupported, "else branch #{node.class} (#{loc(node)})"
    end
  end

  def call(node)
    raise Unsupported, "block (#{loc(node)})" if node.block
    raise Unsupported, "safe navigation (#{loc(node)})" if node.safe_navigation?
    args = (node.arguments&.arguments || []).map do |a|
      raise Unsupported, "argument #{a.class} (#{loc(a)})" if a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::BlockArgumentNode)
      expr(a)
    end
    name = node.name.to_s

    if node.receiver.nil?
      return { t: "puts", args: args } if name == "puts"
      return { t: "call", name: name, args: args }
    end

    recv = expr(node.receiver)
    if BINOPS.include?(name) && args.size == 1
      { t: "binop", op: name, lhs: recv, rhs: args[0] }
    elsif name == "-@" && args.empty?
      { t: "neg", arg: recv }
    elsif SENDS.include?(name)
      { t: "send", recv: recv, name: name, args: args }
    else
      raise Unsupported, "method call #{name} with receiver (#{loc(node)})"
    end
  end

  def loc(node) = "line #{node.location.start_line}"
end

if $PROGRAM_NAME == __FILE__
  path = ARGV.fetch(0) { abort "usage: ast.rb FILE.rb" }
  begin
    puts JSON.generate(SpinelAst.program(File.read(path), path))
  rescue SpinelAst::Unsupported => e
    warn "unsupported: #{e.message}"
    exit 2
  end
end
