# frozen_string_literal: true

# ast.rb の続き。意味論にない、ブロックつきの組み込みのメソッドを、意味論にある呼び出しの組み合わせに読む（信頼する基盤）。
# docs/decisions/2026-12-24-block-twins.md
#
#   v.minmax { … }             s = v.sort { … }; [s.first, s.last]
#   v.max(n) { … }             v.sort { … }.reverse.first(n)       （min(n) は reverse なし）
#   h.delete(k) { … }          キーがないときだけ、ブロックに k を渡した値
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
    when "minmax" then return j unless args.empty?
    when "max", "min", "delete", "index", "find_index", "rindex" then return j unless args.size == 1 && !%w[splat].include?(args[0][:t])
    else return j
    end

    @pass_id += 1
    var = ->(x) { { t: "var", name: "%bt#{@pass_id}#{x}" } }
    set = ->(x, e, body) { { t: "seq", first: { t: "assign", name: var[x][:name], value: e }, second: body } }
    send = ->(r, n, *as) { { t: "send", recv: r, name: n, args: as } }
    is_a = ->(e, *cs) { cs.map { { t: "is_a", recv: e, class: _1 } }.reduce { |a, b| { t: "or", lhs: a, rhs: b } } }
    r, a = var["r"], var["a"]
    same = j.merge(recv: r, args: args.empty? ? [] : [a])
    sorted = same.merge(name: "sort", args: [])
    cond, body =
      case name
      when "minmax"
        [is_a[r, "Array", "Range"], set["s", sorted, { t: "array", elems: [send[var["s"], "first"], send[var["s"], "last"]] }]]
      when "max", "min"
        count = { t: "and", lhs: is_a[a, "Integer"], rhs: { t: "binop", op: ">=", lhs: a, rhs: { t: "int", v: "0" } } }
        [{ t: "and", lhs: is_a[r, "Array", "Range"], rhs: count },
         # 0 個ならブロックを呼ばない
         { t: "if", cond: { t: "binop", op: "==", lhs: a, rhs: { t: "int", v: "0" } }, then: { t: "array", elems: [] }, else: send[name == "max" ? send[sorted, "reverse"] : sorted, "first", a] }]
      when "delete"
        return j if j[:params].size > 1

        # ブロックを1度だけ呼んで、その値を返す（`[nil, k].inject { |_, k| … }`）。`break` の値もそのまま返る
        ignored = "%bt#{@pass_id}n"
        once = same.merge(recv: { t: "array", elems: [{ t: "nil" }, a] }, name: "inject", args: [], params: [ignored] + j[:params], locals: [ignored] + j[:locals])
        # 凍っていれば、キーがなくても delete が FrozenError にする
        [is_a[r, "Hash"], set["h", send[r, "key?", a], set["v", send[r, "delete", a], { t: "if", cond: var["h"], then: var["v"], else: once }]]]
      else
        [is_a[r, "Array"], send[r, name, a]]
      end
    out = { t: "if", cond:, then: body, else: same }
    out = set["a", args[0], out] unless args.empty?
    set["r", j[:recv], out]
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
