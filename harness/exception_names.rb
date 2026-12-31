# frozen_string_literal: true

# NameError・NoMethodError の `name`（docs/decisions/2026-12-30-exception-range-rest.md）。harness/ast.rb が使う。信頼する基盤。
#
# 意味論は、評価器が起こした例外の `name` を、例外の文（`undefined method 'f' for …`）から決める。プログラムが自分で作った例外は、同じ文でも
# `name` は nil なので、`name` を呼ぶプログラムでは、作るところで `nil.%exc("named", 例外, nil)` と印をつける。
#
# 文字列で呼んだ名前（`x.send("f")`）は、それまでに Symbol になっていなければ、CRuby の `name` は String を返す。Symbol になっているかは、
# 文面のどこかに同じ名前が書いてあるときだけ決まるので、文字列で呼びうるプログラムでは `name` を `nil.%exc("name_in", 例外, 名前…)` に読む。
module ExceptionNames
  module_function

  FAMILY = %w[NameError NoMethodError].freeze
  # 名前を渡す呼び出しと、String を返しうる引数
  TAKERS = %i[send __send__ public_send method public_method instance_method public_instance_method singleton_method const_get define_method alias_method
              undef_method remove_method remove_const class_variable_get class_variable_set instance_variable_get instance_variable_set
              private_class_method public_class_method private public protected module_function remove_instance_variable private_constant attr attr_reader attr_writer attr_accessor inject reduce].freeze

  # 渡した名前を表に残す関数（harness/source_rewrite_error_fields.rb）
  MADE = "__sr_error_made"

  # いつも Symbol になっている名前（演算子など）
  SYMBOLS = (["[]", "[]="] + %w[+ - * / % ** < > <= >= == != ! <=> === << >> & | ^ ~ =~ +@ -@ call each to_s to_str to_ary to_a to_i coerce]).freeze

  # original: 書き換える前の文面
  def mark(program, original, &foreign)
    own = program.reject { foreign.call(_1[:name].to_s) }
    return program unless reads_name?(own)

    parents = program.select { _1[:t] == "class" }.to_h { [_1[:name], _1[:parent]] }
    @family = FAMILY + parents.keys.select { |c| family?(c, parents) }
    @original = original
    @names = given_names(original)
    @held = 0
    program.map { foreign.call(_1[:name].to_s) ? _1 : walk(_1) }
  end

  def family?(name, parents)
    seen = []
    while parents.key?(name) && !seen.include?(name)
      seen << name
      name = parents[name]
    end
    FAMILY.include?(name)
  end

  # 文字列で名前を渡しうるなら、文面に書いてある名前の並び。なければ nil
  def given_names(original)
    nodes = []
    work = [Prism.parse(original).value]
    while (n = work.pop)
      nodes << n
      work.concat(n.compact_child_nodes)
    end
    return nil unless nodes.any? { |n| string_name?(n) }

    SYMBOLS | nodes.flat_map do |n|
      case n
      when Prism::SymbolNode then n.unescaped
      when Prism::StringNode, Prism::XStringNode, Prism::RegularExpressionNode then []
      else n.respond_to?(:name) ? n.name.to_s : []
      end
    end.reject(&:empty?)
  end

  # Symbol でない値を、名前として渡しうるか
  def string_name?(n)
    case n
    when Prism::BlockArgumentNode then !(n.expression.nil? || n.expression.is_a?(Prism::SymbolNode) || n.expression.is_a?(Prism::LocalVariableReadNode))
    when Prism::CallNode
      return false unless n.arguments && TAKERS.include?(n.name)

      as = n.arguments.arguments
      as = as.take(1) unless n.name.match?(/\A(?:private|public|protected|module_function|undef|remove|alias|attr)/)
      # `xs.inject(0) { … }`
      return false if %i[inject reduce].include?(n.name) && n.block.is_a?(Prism::BlockNode)

      as.any? { |a| [Prism::SymbolNode, Prism::DefNode, Prism::IntegerNode, Prism::FloatNode].none? { |k| a.is_a?(k) } }
    else false
    end
  end

  def reads_name?(program)
    stack = program.dup
    family = reads = false
    until stack.empty?
      n = stack.pop
      next stack.concat(n) if n.is_a?(Array)
      next unless n.is_a?(Hash)

      reads ||= name_read?(n)
      family ||= n[:t] == "rescue" || n[:t] == "rescue_ex" || (n[:t] == "send" && %w[%exc_new %exc].include?(n[:name]))
      return true if reads && family

      stack.concat(n.values)
    end
    false
  end

  def name_read?(n) = n[:t] == "send" && n[:name] == "name" && n[:args] == []

  def exc_op(name, *args) = { t: "send", recv: { t: "nil" }, name: "%exc", args: [{ t: "str", v: name }, *args] }

  # 印を外した値
  def bare(n) = n[:t] == "send" && n[:name] == "%exc" && n[:args][0][:v] == "named" ? n[:args][1] : n

  def named(value) = exc_op("named", value, { t: "nil" })

  def walk(node)
    return node.map { walk(_1) } if node.is_a?(Array)
    return node unless node.is_a?(Hash)

    n = node.transform_values { walk(_1) }
    case n[:t]
    when "raise_c"
      return n unless @family.include?(n[:class]) && !reader_text?(n[:msg])

      { t: "raise_v", value: named({ t: "send", recv: { t: "nil" }, name: "%exc_new", args: [{ t: "str", v: n[:class] }, n[:msg]] }) }
    when "new" then @family.include?(n[:class]) ? named(n) : n
    when "send" then sent(n)
    when "call" then n[:name] == MADE ? n.merge(args: n[:args].map { bare(_1) }) : n
    else n
    end
  end

  def sent(n)
    first = n[:args][0]
    return read(n) if name_read?(n) && @names
    return named(n) if n[:name] == "%exc_new" && @family.include?(first[:v])
    return named(n) if n[:name] == "%conv" && first[:v] == "%class_new"
    return n unless n[:name] == "%exc"
    # `NameError.new(m, 名前)`。内側につけた印を外す
    return n.merge(args: [first, n[:args][1][:args][1], *n[:args].drop(2)]) if first[:v] == "named"
    return named(n) if first[:v] == "new" && @family.include?(n[:args][1][:v])
    raise SpinelAst::Unsupported, "raise of a NameError with cause: in a program that reads its name" if first[:v] == "raise_cause" && @family.include?(n[:args][1][:v])

    n
  end

  # 書き換えが置いた例外の文か（元の文面にない文字列がある）
  def reader_text?(msg)
    texts = (msg[:t] == "interp" ? msg[:parts] : [msg]).select { _1.is_a?(Hash) && _1[:t] == "str" }.map { _1[:v].b }
    texts.any? { !@original.include?(_1) }
  end

  def read(n)
    var = { t: "var", name: "%named_#{@held += 1}" }
    ask = { t: "if", cond: { t: "is_a", recv: var, class: "NameError" }, then: exc_op("name_in", var, *@names.map { { t: "str", v: _1 } }), else: n.merge(recv: var) }
    { t: "seq", first: { t: "assign", name: var[:name], value: n[:recv] }, second: ask }
  end
end
