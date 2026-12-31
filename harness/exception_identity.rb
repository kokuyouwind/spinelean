# frozen_string_literal: true

# 例外のオブジェクトの番号（docs/decisions/2026-12-27-object-identity.md）。harness/ast.rb が使う。信頼する基盤。
#
# 意味論の例外は番地を持たない値なので、`equal?` を書くプログラムでは、`equal?` が同じものかを答えられるように、例外に番号をつける。
# - 例外を作る式（`C.new`）と、`rescue` の節の変数: `nil.%conv("%exc_id", 値)`。番号がまだなければ、新しい番号をつける
# - 値の `raise v`: `nil.%conv("%exc_old", v)`。番号のない例外なら、番号の決まらない印をつける。同じ例外を2度 `raise` したときに、
#   捕まえたところで別々の番号がつかないようにするため
# 番号のない例外と、番号の決まらない例外の `equal?` は、意味論の対象外のまま。`name` の印（harness/exception_names.rb）は番号と同じ場所に
# 入るので、印のある例外には番号をつけない。
module ExceptionIdentity
  module_function

  ASKS = %w[%same %same_frozen %tag].freeze

  # classes: 組み込みの例外クラスの名前。foreign: 読む側が足した名前か
  def mark(program, classes, &foreign)
    @foreign = foreign
    return program unless asks?(program)

    parents = program.select { _1[:t] == "class" }.to_h { [_1[:name], _1[:parent]] }
    @exceptions = parents.keys.select { |c| exception?(c, parents, classes) }
    program.map { _1[:name] && @foreign.call(_1[:name]) ? _1 : walk(_1) }
  end

  def exception?(name, parents, classes)
    seen = []
    while parents.key?(name) && !seen.include?(name)
      seen << name
      name = parents[name]
    end
    classes.include?(name)
  end

  def conv(name, value) = { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: name }, value] }

  # 入れ子の深い AST でもスタックを使わないように、手で積んで調べる
  def asks?(program)
    same = exception = false
    stack = program.reject { _1[:name] && @foreign.call(_1[:name]) }
    until stack.empty? || (same && exception)
      n = stack.pop
      next stack.concat(n) if n.is_a?(Array)
      next unless n.is_a?(Hash)

      same ||= n[:name] == "%conv" && n[:t] == "send" && ASKS.include?(n[:args][0][:v])
      exception ||= n[:t] == "rescue" || made?(n)
      stack.concat(n.values)
    end
    same && exception
  end

  # 例外を作る内部の呼び出し
  def made?(n)
    n[:t] == "send" && (n[:name] == "%exc_new" || (n[:name] == "%exc" && n[:args][0][:v] == "new") ||
                        (n[:name] == "%conv" && n[:args][0][:v] == "%class_new"))
  end

  def walk(node)
    return node.map { walk(_1) } if node.is_a?(Array)
    return node unless node.is_a?(Hash)

    n = node.transform_values { walk(_1) }
    case n[:t]
    when "send" then named?(n) ? n.merge(args: [n[:args][0], bare(n[:args][1]), *n[:args].drop(2)]) : numbered(n)
    when "new" then numbered(n)
    when "rescue" then n.merge(handlers: n[:handlers].zip(n[:arms]).map { |h, arm| handler(h, arm[:var]) })
    when "raise_v" then own?(n[:value]) ? n : n.merge(value: conv("%exc_old", n[:value]))
    else n
    end
  end

  def numbered(n) = made?(n) || (n[:t] == "new" && @exceptions.include?(n[:class])) ? conv("%exc_id", n) : n

  def named?(n) = n[:name] == "%exc" && n[:args][0][:v] == "named"

  # 番号を外した値
  def bare(n) = n[:name] == "%conv" && n[:args][0][:v] == "%exc_id" ? n[:args][1] : n

  # いま捕まえた例外をそのまま `raise` し直す内部の変数か、例外でないとわかる値か
  def own?(v) = v[:t] == "str" || (v[:t] == "var" && v[:name].start_with?("%"))

  # 節の頭で、節の変数の例外に番号をつける
  def handler(body, var)
    return body unless var && var[:t] == "var"

    { t: "seq", first: { t: "assign", name: var[:name], value: conv("%exc_id", { t: "var", name: var[:name] }) }, second: body }
  end
end
