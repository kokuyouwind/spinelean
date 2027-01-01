# frozen_string_literal: true

# `==` を定義したクラスのあるプログラムの、配列・Hash・Struct の中身を比べる呼び出しの読み方（信頼する基盤。
# docs/decisions/2026-12-27-object-identity.md）。
#
# 意味論の `==`（`eqH`）はメソッドを呼べないので、`[A.new] == [A.new]` や `[[A.new]].include?([A.new])` は意味論の対象外になる。
# ユーザーの `==` を順に呼ぶ `nil.%conv("%nest_eq", a, b)`・`nil.%conv("%nest_find", "include?", xs, x)` に読む。どちらも、
# 比べるものが入れ子でなければ前と同じ `==` を呼ぶ。
module NestedEq
  module_function

  # 引数を `==` で比べるメソッド（引数1つでブロックなし）。値は、配列・Hash のどちらのメソッドか
  FINDS = {
    "include?" => %w[Array], "member?" => %w[Array], "index" => %w[Array], "find_index" => %w[Array], "rindex" => %w[Array],
    "count" => %w[Array], "delete" => %w[Array], "assoc" => %w[Array], "rassoc" => %w[Array Hash],
    "value?" => %w[Hash], "has_value?" => %w[Hash], "key" => %w[Hash]
  }.freeze
  # 引数の `===` で比べるもの。引数が配列か Hash のときだけ `==` になる
  CASES = %w[any? all? none? one? grep].freeze
  SCALARS = %w[int float str sym nil bool interp true false].freeze

  # program: 読み終えたトップレベルの並び。foreign: 読む側が足した名前か（クラスだけを除く。足した関数は、ユーザーの値を比べる）
  def mark(program, &foreign)
    @count = 0
    @plain_eq = without_order(program)
    @rational = program.to_s.match?(/"(?:Rational|to_r|rationalize|quo)"/)
    program.map { |top| top[:name] && top[:t] != "def" && foreign.call(top[:name]) ? top : walk(top) }
  end

  # `eql?` を定義したクラス・Struct のあるプログラムの `a.eql?(b)` と、`h.rehash`（docs/decisions/2027-01-01-object-show-order-keys.md）。
  # structs: `eql?` を定義していない Struct・Data のクラスの名前
  def mark_eql(program, structs, &foreign)
    @eql_classes = %w[Array Hash] + structs
    @count ||= 0
    program.map { |top| top[:name] && top[:t] != "def" && foreign.call(top[:name]) ? top : walk_eql(top) }
  end

  def walk_eql(node)
    case node
    when Array then node.map { walk_eql(_1) }
    when Hash
      n = node.transform_values { walk_eql(_1) }
      case n
      in { t: "send", recv:, name: "eql?", args: [arg] } if !scalar?(recv) && !scalar?(arg)
        r, x = temp, temp
        set(r, recv, set(x, arg, twin(r, @eql_classes, conv("%nest_eql", r, x), n.merge(recv: r, args: [x]))))
      in { t: "send", recv:, name: "rehash", args: [] }
        r = temp
        set(r, recv, twin(r, %w[Hash], conv("%rehash", r), n.merge(recv: r)))
      else n
      end
    else node
    end
  end

  # r が classes のどれかの値なら found、ほかは plain
  def twin(var, classes, found, plain)
    classes.reduce(plain) { |e, c| { t: "if", cond: { t: "is_a", recv: var, class: c }, then: found, else: e } }
  end

  def walk(node)
    case node
    when Array then node.map { walk(_1) }
    when Hash then rewrite(node.transform_values { walk(_1) })
    else node
    end
  end

  def rewrite(n)
    case n
    in { t: "op_call", op: "==", lhs:, rhs: }
      scalar?(lhs) || scalar?(rhs) ? n : conv("%nest_eq", lhs, rhs)
    in { t: "binop" | "op_call", op: "%", lhs:, rhs: } if @rational then zero_eq(n, lhs, rhs, %w[Rational]) { |l, r| n.merge(lhs: l, rhs: r) }
    in { t: "send", recv:, name: "%" | "modulo" | "divmod" | "fdiv", args: [arg] } if @rational then zero_eq(n, recv, arg, %w[Rational]) { |r, x| n.merge(recv: r, args: [x]) }
    in { t: "send", recv:, name: "div", args: [arg] } then zero_eq(n, recv, arg, %w[Rational Float]) { |r, x| n.merge(recv: r, args: [x]) }
    in { t: "send", recv:, name: "clamp", args: [lo, hi] } if @rational && @plain_eq.any? then clamp_ends(n, recv, lo, hi)
    in { t: "send", recv:, name: "sort" | "sort!" | "min" | "max" | "minmax", args: [*] } if @plain_eq.any? then ordered(n, recv)
    in { t: "send", recv:, name:, args: [arg] } if !scalar?(recv) && (!scalar?(arg) || FINDS[name]&.include?("Hash"))
      send_node(n, recv, name, arg)
    else n
    end
  end

  def send_node(node, recv, name, arg)
    return case_eq(node, recv, arg) if name == "==="

    classes = CASES.include?(name) ? %w[Array] : FINDS[name]
    return node unless classes

    r, x = temp, temp
    find = conv("%nest_find", { t: "str", v: name }, r, x)
    plain = node.merge(recv: r, args: [x])
    body = classes.reduce(plain) { |e, c| { t: "if", cond: { t: "is_a", recv: r, class: c }, then: find, else: e } }
    # `any?(x)` などは `x === e`。`x` が配列か Hash のときだけ `==` になる
    body = %w[Array Hash].reduce(plain) { |e, c| { t: "if", cond: { t: "is_a", recv: x, class: c }, then: body, else: e } } if CASES.include?(name)
    set(r, recv, set(x, arg, body))
  end

  # `Numeric#div` は、割る数を `0 == x` で調べてから割る（Rational の `%`・`modulo`・`divmod`・`fdiv` も）。x がファイルのクラスのオブジェクトなら、その `==` を呼ぶ
  def zero_eq(node, recv, arg, classes)
    return node if scalar?(arg)

    r, x = temp, temp
    plain = yield(r, x)
    numeric = %w[Integer Float Rational Complex].map { { t: "is_a", recv: x, class: _1 } }.reduce { |a, b| { t: "or", lhs: a, rhs: b } }
    stop = { t: "if", cond: numeric, then: plain, else: { t: "send", recv: { t: "nil" }, name: "%oom:division by an object with its own ==", args: [] } }
    set(r, recv, set(x, arg, classes.reduce(plain) { |e, c| { t: "if", cond: { t: "is_a", recv: r, class: c }, then: stop, else: e } }))
  end

  # `==` を持ち `<=>` を持たないクラス。値を並べると、`Object#<=>` が `==` を呼ぶ
  def without_order(program)
    program.select { |c| c[:t] == "class" }.filter_map do |c|
      names = c[:members].map { _1[:name] }
      c[:name] if names.include?("==") && !names.include?("<=>")
    end
  end

  def ordered(node, recv)
    r, e = temp, temp
    cond = @plain_eq.map { { t: "is_a", recv: e, class: _1 } }.reduce { |a, b| { t: "or", lhs: a, rhs: b } }
    found = { t: "send_block", recv: r, name: "any?", args: [], params: [e[:name]], locals: [e[:name]], body: cond }
    stop = { t: "send", recv: { t: "nil" }, name: "%oom:an order of objects with their own ==", args: [] }
    body = { t: "if", cond: { t: "is_a", recv: r, class: "Array" }, then: { t: "if", cond: found, then: stop, else: node.merge(recv: r) }, else: node.merge(recv: r) }
    set(r, recv, body)
  end

  # Rational の `clamp(lo, hi)` は、先に `lo <=> hi` をする
  def clamp_ends(node, recv, low, high)
    r, lo, hi = temp, temp, temp
    plain = node.merge(recv: r, args: [lo, hi])
    own = @plain_eq.map { { t: "is_a", recv: lo, class: _1 } }.reduce { |a, b| { t: "or", lhs: a, rhs: b } }
    stop = { t: "send", recv: { t: "nil" }, name: "%oom:an order of objects with their own ==", args: [] }
    body = { t: "if", cond: { t: "is_a", recv: r, class: "Rational" }, then: { t: "if", cond: own, then: stop, else: plain }, else: plain }
    set(r, recv, set(lo, low, set(hi, high, body)))
  end

  # `x === v` は、x が配列か Hash なら `==` と同じ
  def case_eq(node, recv, arg)
    return conv("%nest_eq", recv, arg) if container?(recv)

    r, x = temp, temp
    body = %w[Array Hash].reduce(node.merge(recv: r, args: [x])) { |e, c| { t: "if", cond: { t: "is_a", recv: r, class: c }, then: conv("%nest_eq", r, x), else: e } }
    set(r, recv, set(x, arg, body))
  end

  def set(var, value, rest) = { t: "seq", first: { t: "assign", name: var[:name], value: }, second: rest }
  def temp = { t: "var", name: "%nest#{@count += 1}" }
  def scalar?(node) = SCALARS.include?(node[:t])
  def container?(node) = %w[array hash].include?(node[:t])
  def conv(name, *args) = { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: name }, *args] }
end
