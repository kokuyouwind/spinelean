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
  # レシーバつきで読む組み込みメソッド（段階2。docs/decisions/2026-11-30-string.md。段階4で配列のものを足した）
  # 段階6（docs/decisions/2026-11-30-float.md）で Float のもの（to_f floor ceil round）を足した
  SENDS = %w[length [] to_s to_i size []= push pop to_f floor ceil round].freeze
  # ブロックつきで読む組み込みメソッド（段階4。docs/decisions/2026-11-30-heap-array-block.md）
  BLOCK_SENDS = %w[each map times].freeze
  # ブロックを Proc にする Kernel のメソッド（段階7でも入れない。docs/decisions/2026-11-30-block-control.md）。
  # block_given? は段階7で入れた（引数なし・レシーバなし・ブロックなしだけ）
  NO_BLOCK_KERNEL = %w[proc lambda iterator?].freeze
  ATTRS = %i[attr_reader attr_writer attr_accessor].freeze

  module_function

  # BalasRuby のメソッド名（段階3。意味論の isMethodName と同じ形。予約した名前は意味論の ClassDef.ok が外す）
  METHOD_NAME = /\A[a-z_][A-Za-z0-9_]*[?!]?\z/

  def program(source, path = "(source)")
    result = Prism.parse(source, filepath: path)
    raise Unsupported, "parse error: #{result.errors.map(&:message).join('; ')}" unless result.success?

    stmts = result.value.statements.body
    # レシーバつきの呼び出し `x.m` として読むメソッド名（どれかのクラスのメンバー）
    @class_methods = stmts.grep(Prism::ClassNode).flat_map { |c| class_member_names(c) }.uniq
    # ブロックつきの呼び出し `f(...) { }` をトップレベルのメソッドとして読む名前（段階7）
    @top_methods = stmts.grep(Prism::DefNode).map { |d| d.name.to_s }.uniq
    @ctx = nil
    # いちばん内側の、next / break が抜ける先（:block か :while。メソッドの本体やトップレベルでは nil）。段階7
    @jump = nil
    stmts.map { |n| top(n) }
  end

  def top(node)
    case node
    when Prism::DefNode
      raise Unsupported, "def with receiver (#{loc(node)})" if node.receiver
      { t: "def", name: node.name.to_s, params: params(node.parameters), body: with_jump(nil) { body(node.body) } }
    when Prism::ClassNode then class_node(node)
    else
      { t: "expr", e: expr(node) }
    end
  end

  # クラスの本体の文（attr_reader と def だけ）
  def class_body(node)
    case node.body
    when nil then []
    when Prism::StatementsNode then node.body.body
    else raise Unsupported, "class body #{node.body.class} (#{loc(node)})"
    end
  end

  def class_member_names(node)
    class_body(node).flat_map do |n|
      case n
      when Prism::DefNode then [n.name.to_s]
      when Prism::CallNode
        names = ATTRS.include?(n.name) ? reader_names(n) : []
        case n.name
        when :attr_reader then names
        when :attr_writer then names.map { |x| "#{x}=" }
        when :attr_accessor then names + names.map { |x| "#{x}=" }
        else []
        end
      else []
      end
    end
  end

  def reader_names(node)
    (node.arguments&.arguments || []).map do |a|
      raise Unsupported, "attr_reader argument #{a.class} (#{loc(a)})" unless a.is_a?(Prism::SymbolNode)
      a.unescaped
    end
  end

  # class C ... end（段階3。docs/decisions/2026-11-30-value-object.md）。継承・入れ子・再オープンは入れない
  def class_node(node)
    raise Unsupported, "superclass (#{loc(node)})" if node.superclass
    raise Unsupported, "class path #{node.constant_path.class} (#{loc(node)})" unless node.constant_path.is_a?(Prism::ConstantReadNode)
    name = node.constant_path.name.to_s
    # 組み込みのクラスや定数を開き直さない（意味論の reservedClassNames より広く、実行中の Ruby の定数で見る）
    raise Unsupported, "class #{name} reopens a builtin constant (#{loc(node)})" if Object.const_defined?(name)
    names = class_member_names(node)
    members = class_body(node).map do |n|
      case n
      when Prism::CallNode
        raise Unsupported, "class body call #{n.name} (#{loc(n)})" unless ATTRS.include?(n.name) && n.receiver.nil? && n.block.nil?
        reader_names(n).flat_map do |x|
          case n.name
          when :attr_reader then [{ t: "reader", name: x }]
          when :attr_writer then [{ t: "writer", name: x }]
          else [{ t: "reader", name: x }, { t: "writer", name: x }]
          end
        end
      when Prism::DefNode
        raise Unsupported, "def with receiver (#{loc(n)})" if n.receiver
        mname = n.name.to_s
        raise Unsupported, "method name #{mname} (#{loc(n)})" unless METHOD_NAME.match?(mname)
        @ctx = { members: names, init: mname == "initialize" }
        begin
          { t: "def", name: mname, params: params(n.parameters), body: with_jump(nil) { body(n.body) } }
        ensure
          @ctx = nil
        end
      else raise Unsupported, "class body #{n.class} (#{loc(n)})"
      end
    end.flatten
    { t: "class", name:, members: }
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
    when Prism::FloatNode then float_lit(node)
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
      # 条件の中の next / break は入れない（段階7）
      { t: "while", cond: with_jump(nil) { expr(node.predicate) }, body: with_jump(:while) { body(node.statements) } }
    when Prism::NextNode then jump_node(node, "next")
    when Prism::BreakNode then jump_node(node, "break")
    when Prism::StringNode then { t: "str", v: string_value(node) }
    when Prism::InterpolatedStringNode
      { t: "interp", parts: node.parts.map { |part| interp_part(part) } }
    when Prism::SelfNode
      raise Unsupported, "self outside an instance method (#{loc(node)})" unless @ctx
      { t: "self" }
    when Prism::InstanceVariableReadNode
      raise Unsupported, "instance variable outside an instance method (#{loc(node)})" unless @ctx
      { t: "ivar", name: node.name.to_s }
    when Prism::InstanceVariableWriteNode
      # インスタンスメソッドの中だけ。initialize の外で書くクラスはヒープに置く（段階4。意味論の ClassDef.mutable）
      raise Unsupported, "instance variable assignment outside an instance method (#{loc(node)})" unless @ctx
      { t: "ivar_set", name: node.name.to_s, value: expr(node.value) }
    when Prism::YieldNode
      # ブロックを渡されたメソッドの中の yield（段階5）。トップレベルの yield は Prism が構文エラーにする
      { t: "yield", args: (node.arguments&.arguments || []).map { |a|
        raise Unsupported, "yield argument #{a.class} (#{loc(a)})" if a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::BlockArgumentNode)
        expr(a)
      } }
    when Prism::ArrayNode
      { t: "array", elems: node.elements.map { |e|
        raise Unsupported, "array element #{e.class} (#{loc(e)})" if e.is_a?(Prism::SplatNode) || e.is_a?(Prism::KeywordHashNode)
        expr(e)
      } }
    else raise Unsupported, "#{node.class} (#{loc(node)})"
    end
  end

  # 意味論が扱う文字列は ASCII（0〜127）だけ。エスケープを展開した後のバイト列で確かめる
  # Float のリテラル（段階6）。ソースの10進表記を仮数 m と指数 e（値は m × 10^e）にそのまま写す。
  # 倍精度への丸めは意味論（floatLit）が行う。負のリテラル `-1.5` は単項マイナスにする
  FLOAT_LIT = /\A([+-]?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?\z/

  def float_lit(node)
    lit = float_lit_json(node.slice) or raise Unsupported, "float literal #{node.slice} (#{loc(node)})"
    # 読み方の自己検査: 仮数と指数から CRuby が読んだ値が、Prism の値（符号を含む）と同じか
    pos = lit[:t] == "neg" ? lit[:arg] : lit
    v = Float("#{pos[:m]}e#{pos[:e]}")
    raise Unsupported, "float literal #{node.slice} misread (#{loc(node)})" unless (lit[:t] == "neg" ? -v : v).eql?(node.value)
    lit
  end

  # Float のリテラルのソース（`1.5`・`-2e3`・`1_000.5` など）を JSON にする。読めなければ nil（harness/fuzz.rb も使う）
  def float_lit_json(text)
    m = FLOAT_LIT.match(text.delete("_")) or return nil
    int, frac, exp = m[2], m[3] || "", (m[4] || "0").to_i
    lit = { t: "float", m: (int + frac).to_i.to_s, e: (exp - frac.size).to_s }
    m[1] == "-" ? { t: "neg", arg: lit } : lit
  end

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

  # ブロック `{ |x| ... }`（段階4）。引数は単純な名前だけ。ブロックの中だけの変数は Prism の locals。
  # 引数が2つ以上のブロックは、ユーザー定義のメソッドに渡すとき（yield で呼ばれる）だけ意味がある（段階5）。
  # 組み込みの each などに渡すと、意味論は対象外にする
  def block(node)
    raise Unsupported, "block argument (#{loc(node)})" unless node.is_a?(Prism::BlockNode)
    params =
      case node.parameters
      when nil then []
      when Prism::BlockParametersNode
        raise Unsupported, "block-local variable declaration (#{loc(node)})" unless node.parameters.locals.empty?
        params(node.parameters.parameters)
      else raise Unsupported, "block parameters #{node.parameters.class} (#{loc(node)})"
      end
    { params:, locals: node.locals.map(&:to_s), body: with_jump(:block) { body(node.body) } }
  end

  # next / break（段階7。docs/decisions/2026-11-30-block-control.md）。値は0個（nil）か1個。
  # ブロックか while の本体の中だけ（それ以外は Prism も構文エラーにする）
  def jump_node(node, tag)
    raise Unsupported, "#{tag} outside a block or while body (#{loc(node)})" unless @jump
    args = node.arguments&.arguments || []
    raise Unsupported, "#{tag} with #{args.size} values (#{loc(node)})" if args.size > 1
    raise Unsupported, "#{tag} argument #{args[0].class} (#{loc(node)})" if args[0].is_a?(Prism::SplatNode)
    { t: tag, value: args.empty? ? { t: "nil" } : expr(args[0]) }
  end

  def with_jump(kind)
    saved = @jump
    @jump = kind
    yield
  ensure
    @jump = saved
  end

  # ブロックつきの呼び出し。組み込みの each・map・times（段階4。引数なし）と、ユーザー定義のクラスのメソッド（段階5）。
  # クラスの中でレシーバなしに書いたメンバーの呼び出しは self.m と同じ
  def block_call(node)
    name = node.name.to_s
    raise Unsupported, "block on a constant (#{loc(node)})" if node.receiver.is_a?(Prism::ConstantReadNode)
    recv =
      if node.receiver
        expr(node.receiver)
      elsif @ctx && @ctx[:members].include?(name)
        { t: "self" }
      elsif @top_methods.include?(name)
        # トップレベルのメソッドにブロックを渡す（段階7）
        b = block(node.block)
        return { t: "call_block", name:, args: call_args(node), params: b[:params], locals: b[:locals], body: b[:body] }
      else
        raise Unsupported, "block on #{name} without a receiver (#{loc(node)})"
      end
    user = @class_methods.include?(name)
    raise Unsupported, "block on #{name} (#{loc(node)})" unless user || BLOCK_SENDS.include?(name)
    raise Unsupported, "block on #{name} with arguments (#{loc(node)})" if !user && node.arguments
    b = block(node.block)
    { t: "send_block", recv:, name:, args: call_args(node), params: b[:params], locals: b[:locals], body: b[:body] }
  end

  def call_args(node)
    (node.arguments&.arguments || []).map do |a|
      raise Unsupported, "argument #{a.class} (#{loc(a)})" if a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::BlockArgumentNode)
      expr(a)
    end
  end

  def call(node)
    raise Unsupported, "safe navigation (#{loc(node)})" if node.safe_navigation?
    return block_call(node) if node.block
    raise Unsupported, "#{node.name} (#{loc(node)})" if NO_BLOCK_KERNEL.include?(node.name.to_s) && node.receiver.nil?
    args = call_args(node)
    name = node.name.to_s
    if name == "block_given?" && node.receiver.nil?
      raise Unsupported, "block_given? with arguments (#{loc(node)})" unless args.empty?
      return { t: "block_given" }
    end

    if node.receiver.nil?
      return { t: "puts", args: args } if name == "puts"
      # クラスの中で、そのクラスのメンバーをレシーバなしで呼ぶのは self.m（initialize の中では意味論の対象外になる）
      return { t: "send", recv: { t: "self" }, name: name, args: args } if @ctx && @ctx[:members].include?(name)
      return { t: "call", name: name, args: args }
    end

    if node.receiver.is_a?(Prism::ConstantReadNode)
      raise Unsupported, "constant method #{node.receiver.name}.#{name} (#{loc(node)})" unless name == "new"
      return { t: "new", class: node.receiver.name.to_s, args: args }
    end

    recv = expr(node.receiver)
    if BINOPS.include?(name) && args.size == 1
      { t: "binop", op: name, lhs: recv, rhs: args[0] }
    elsif name == "-@" && args.empty?
      { t: "neg", arg: recv }
    elsif SENDS.include?(name) || @class_methods.include?(name)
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
