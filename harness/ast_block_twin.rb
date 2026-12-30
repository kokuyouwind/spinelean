# frozen_string_literal: true

# ast.rb の続き。意味論にない、ブロックつきの組み込みのメソッドを、意味論にある呼び出しの組み合わせに読む（信頼する基盤）。
# docs/decisions/2026-12-24-block-twins.md
#
#   v.max(n) { … }             v.to_a.%nmin(true, n) { … }         （min(n) は false。`nminBlockO`）
#   v.index(x) { … }           v.index(x)                          （ブロックは使われない）
#   v.sort_by.with_index { |x, i| … }   番号を数える変数を使って v.sort_by { |x| … }
#
# 受け手が Array など、表にあるクラスのときだけ読み替え、ほかのクラスなら元の呼び出しのままにする。
module SpinelAst
  # ブロックなしで Enumerator を返し、with_index の番号をすぐに使うもの => 値を1つ渡す受け手
  TWIN_INDEXED = %w[sort_by group_by take_while drop_while find detect find_index index partition min_by max_by].freeze

  module_function

  # j は `send_block` の AST
  def block_twin(j)
    name, args = j[:name], j[:args]
    case name
    when "max", "min", "index", "find_index", "rindex" then return j unless args.size == 1 && !%w[splat].include?(args[0][:t])
    else return j
    end

    @pass_id += 1
    var = ->(x) { { t: "var", name: "%bt#{@pass_id}#{x}" } }
    set = ->(x, e, body) { { t: "seq", first: { t: "assign", name: var[x][:name], value: e }, second: body } }
    send = ->(r, n, *as) { { t: "send", recv: r, name: n, args: as } }
    is_a = ->(e, c) { { t: "is_a", recv: e, class: c } }
    r, a = var["r"], var["a"]
    # Range は、始まりが Integer で終わりのあるもの（終わりがなければ、個数を見る前に RangeError になる）
    ends = { t: "and", lhs: is_a[send[r, "begin"], "Integer"], rhs: { t: "not", arg: is_a[send[r, "end"], "NilClass"] } }
    list = { t: "or", lhs: is_a[r, "Array"], rhs: { t: "and", lhs: is_a[r, "Range"], rhs: ends } }
    same = j.merge(recv: r, args: [a])
    cond, body =
      case name
      when "max", "min"
        # Spinel は、ブロックがあると `long` に収まらない負の数も「negative size」にする
        long = { t: "binop", op: ">=", lhs: a, rhs: { t: "int", v: (-2**63).to_s } }
        count = { t: "and", lhs: is_a[a, "Integer"], rhs: { t: "or", lhs: long, rhs: { t: "not", arg: send[{ t: "nil" }, "%spinel"] } } }
        # 負の数と大きすぎる数は、要素を見る前に例外になる。空の配列の `max(n)` の例外と同じ
        check = send[{ t: "array", elems: [] }, name, a]
        sort = same.merge(recv: send[r, "to_a"], name: "%nmin", args: [{ t: (name == "max").to_s }, a])
        [{ t: "and", lhs: list, rhs: count },
         # 0 個ならブロックを呼ばない
         { t: "if", cond: { t: "binop", op: "==", lhs: a, rhs: { t: "int", v: "0" } }, then: { t: "array", elems: [] }, else: { t: "seq", first: check, second: sort } }]
      else
        [is_a[r, "Array"], send[r, name, a]]
      end
    out = { t: "if", cond:, then: body, else: same }
    set["r", j[:recv], set["a", args[0], out]]
  end

  # 配列・Hash の `v.inspect`・`v.to_s`・`"#{v}"`（name は nil）は、要素の `inspect` を呼ぶ `nil.%conv("%inspect", v)` に読む
  # （docs/decisions/2026-12-26-object-order.md）。`inspect` を定義したクラスのあるファイルだけ。ほかの受け手は元のまま
  SHOWN_PLAIN = %w[str interp int float true false nil sym self].freeze
  # 値が配列や Hash にならない呼び出し（String か数か nil を返すもの）。同じ名前の自作のメソッドは何を返すかわからないので含めない
  SHOWN_SCALAR = (FreshStrings::FRESH_CALLS - FreshStrings::SHARED_NAMES - FreshStrings::MIXED_NAMES +
                  %w[%str_new %format join size length count bytesize to_i to_f to_sym name class ord abs round floor ceil]).freeze
  def shown_twin(recv, name)
    same = ->(r) { name ? { t: "send", recv: r, name:, args: [] } : r }
    return same[recv] if SHOWN_PLAIN.include?(recv[:t]) || (recv[:t] == "send" && SHOWN_SCALAR.include?(recv[:name]) && !(@class_methods + @member_names).include?(recv[:name]))

    @pass_id += 1
    v = { t: "var", name: "%bt#{@pass_id}v" }
    is_a = ->(c) { { t: "is_a", recv: v, class: c } }
    # Enumerator は、配列に入れて表示したものの中身
    shown = conv_call("%inspect", { t: "array", elems: [v] })
    inner = { t: "send", recv: shown, name: "[]", args: [{ t: "range", lo: { t: "int", v: "1" }, hi: { t: "int", v: "-2" }, excl: false }] }
    { t: "seq", first: { t: "assign", name: v[:name], value: recv },
      second: { t: "if", cond: { t: "or", lhs: is_a["Array"], rhs: is_a["Hash"] }, then: conv_call("%inspect", v),
                else: name == "inspect" ? { t: "if", cond: is_a["Enumerator"], then: inner, else: same[v] } : same[v] } }
  end

  # `v.sort_by.with_index(off) { |x, i| … }`・`each_with_index`。読める形でなければ nil
  def indexed_call(node)
    from = node.receiver
    return unless %i[with_index each_with_index].include?(node.name) && node.block.is_a?(Prism::BlockNode) && !node.safe_navigation?
    return unless from.is_a?(Prism::CallNode) && from.receiver && !class_receiver?(from.receiver) && !from.safe_navigation? && from.arguments.nil? && from.block.nil?
    return unless TWIN_INDEXED.include?(from.name.to_s) && !@class_methods.include?(from.name.to_s) && !@class_methods.include?(node.name.to_s)

    off = node.arguments&.arguments || []
    return if off.size > (node.name == :with_index ? 1 : 0) || off.any? { |x| x.is_a?(Prism::SplatNode) || x.is_a?(Prism::KeywordHashNode) }

    recv = expr(from.receiver)
    start = off.empty? ? { t: "int", v: "0" } : expr(off[0])
    b = block(node.block)
    return if b[:params].size > 2

    # 番号の引数を Proc が覚えるときは、代入の形が変わる
    held = b[:params][1] && with_scope(node.block) { cell?(b[:params][1], 0) }

    @pass_id += 1
    r, i = %w[r i].map { { t: "var", name: "%bt#{@pass_id}#{_1}" } }
    set = ->(v, e, body) { { t: "seq", first: { t: "assign", name: v, value: e }, second: body } }
    x, n = b[:params]
    x ||= "%bt#{@pass_id}x"
    body = set[i[:name], { t: "binop", op: "+", lhs: i, rhs: { t: "int", v: "1" } }, b[:body]]
    body = { t: "seq", first: { t: held ? "cassign" : "assign", name: n, value: i }, second: body } if n
    call = { t: "send_block", recv: r, name: from.name.to_s, args: [], params: [x], locals: b[:locals] | [x], body: }
    plain = { t: "send_block", recv: { t: "send", recv: r, name: from.name.to_s, args: [] }, name: node.name.to_s, args: off.empty? ? [] : [i], params: b[:params], locals: b[:locals], body: b[:body] }
    cond = { t: "and", lhs: { t: "or", lhs: { t: "is_a", recv: r, class: "Array" }, rhs: { t: "is_a", recv: r, class: "Range" } }, rhs: { t: "is_a", recv: i, class: "Integer" } }
    set[r[:name], recv, set[i[:name], start, { t: "if", cond:, then: call, else: plain }]]
  end
end
