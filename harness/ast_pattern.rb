# frozen_string_literal: true

# パターンマッチ `case/in`・`e in pat`・`e => pat` の読み替え（docs/decisions/2026-12-18-pattern-matching.md）。
#
# 意味論に新しい式の形は足さず、CRuby がパターンをコンパイルする手順（compile.c の iseq_compile_pattern_each）を
# 既存の式（if・&&・||・代入・メソッドの呼び出し・while・raise）に読み替える（信頼する基盤）。
# パターンの読み替え pat(node, v, ctx) は、v（副作用のない変数の式）に合えば truthy、合わなければ false になる式で、
# 変数の束縛は副作用として起こる（CRuby と同じく、合わなかったパターンの途中までの束縛は残る）。
#
# - 値のパターン `1`・`"a"`・`1..5`・`nil`・`^x`・`^(e)`・定数は `pat === v`。クラス・モジュールの名前は `v.is_a?(C)`（Module#===）
# - 配列のパターン `[a, *r, b]`・`C[...]`・`C(...)` は `v.respond_to?(:deconstruct)`（pm_responds）を調べて `d = v.deconstruct`、
#   d が Array でなければ TypeError、長さを比べて要素ごとに読む。case/in のいちばん外側の配列・find のパターンは、
#   deconstruct の結果を case ごとに1回だけ求めて使い回す（CRuby の deconstruct のキャッシュ）
# - find のパターン `[*, x, *]` は、先頭の位置を 0 から順に while で試す
# - Hash のパターン `{k: p, k2:, **r}` は `v.respond_to?(:deconstruct_keys)` を調べて `d = v.deconstruct_keys(キーの配列)`
#   （`**r` があれば nil）、d が Hash でなければ TypeError、キーごとに `d.key?(k)` と `d[k]`。`**r` は `d.except(キー)`
# - `p | q` は `||`、`p => x` は合ったら x に v を代入、`in p if g` は `&&`
# - 合う枝がなければ NoMatchingPatternError（メッセージは対象の inspect）。パターンが1つだけの形
#   （else のない1つの in と `=>`）は、CRuby と同じく最後に合わなかった理由をメッセージに入れ、
#   キーがなくて合わなかったときは NoMatchingPatternKeyError にする
module SpinelAst
  module_function

  PatCtx = Struct.new(:single, :err, :key, :cache, keyword_init: true)

  def pm_true = { t: "true" }
  def pm_false = { t: "false" }
  def pm_seq(*es) = es.reverse.reduce { |acc, e| { t: "seq", first: e, second: acc } }
  def pm_and(*es) = es.empty? ? pm_true : es.reverse.reduce { |acc, e| { t: "and", lhs: e, rhs: acc } }
  def pm_var(name) = { t: "var", name: }
  def pm_assign(name, value) = { t: "assign", name:, value: }
  def pm_send(recv, name, *args) = { t: "send", recv:, name:, args: }
  # メッセージを読まないファイルでは、`p` と同じ、番地を決まった文字列にした表示（`pattern_quiet?`）
  def pm_inspect(e) = @match_quiet ? conv_call("%inspect_out", e) : (@own_inspect || @uses_address) ? shown_twin(e, "inspect") : pm_send(e, "inspect")
  # パターンの値 pe の表示。lambda の表示は番地を含むので、文を読まないとわかっているときは作らない
  def pm_shown(node, pe) = @match_quiet && node.is_a?(Prism::LambdaNode) ? pm_str("") : pm_inspect(pe)
  def pm_int(n) = { t: "int", v: n.to_s }
  def pm_str(s) = { t: "str", v: s }
  def pm_sym(s) = { t: "sym", v: s }
  def pm_msg(*parts) = { t: "interp", parts: parts.map { |p| p.is_a?(String) ? pm_str(p) : p } }

  def pm_fresh(prefix)
    i = @safe_count
    @safe_count += 1
    "#{prefix}#{i}"
  end

  # 合わなかったとき: パターンが1つだけの形では理由を覚えておく（キーがないときは NoMatchingPatternKeyError の印も）
  def pm_fail(ctx, *parts, key: false)
    return pm_false unless ctx.single

    pm_seq(pm_assign(ctx.err, pm_msg(*parts)), pm_assign(ctx.key, key ? pm_true : pm_false), pm_false)
  end

  def pm_check(ctx, cond, *parts, key: false)
    ctx.single ? { t: "or", lhs: cond, rhs: pm_fail(ctx, *parts, key:) } : cond
  end

  # --- 3つの形 ---

  def case_match_node(node, discard: false)
    raise Unsupported, "case/in without a subject (#{loc(node)})" if node.predicate.nil?
    single = node.conditions.size == 1 && node.else_clause.nil?
    ctx, subj, init = pm_begin(node.predicate, single)
    tops = node.conditions.map { |c| pm_unguard(c.pattern) }
    pm_cache(ctx, init, tops)
    last = node.else_clause.nil? ? pm_raise(ctx, subj) : else_branch(node.else_clause, discard:)
    chain = node.conditions.reverse.reduce(last) do |acc, c|
      { t: "if", cond: pm_in_clause(c.pattern, subj, ctx), then: c.statements.nil? ? { t: "nil" } : body(c.statements, discard:),
        else: acc }
    end
    pm_seq(*init, chain)
  end

  # `e => pat`（値は nil）
  def match_required_node(node)
    ctx, subj, init = pm_begin(node.value, true)
    pm_cache(ctx, init, [node.pattern])
    pm_seq(*init, { t: "if", cond: pat(node.pattern, subj, ctx, top: true), then: { t: "nil" }, else: pm_raise(ctx, subj) })
  end

  # `e in pat`（値は true か false）
  def match_predicate_node(node)
    ctx, subj, init = pm_begin(node.value, false)
    pm_cache(ctx, init, [node.pattern])
    pm_seq(*init, { t: "if", cond: pat(node.pattern, subj, ctx, top: true), then: pm_true, else: pm_false })
  end

  def pm_begin(value_node, single)
    subj = pm_fresh("%pm")
    ctx = PatCtx.new(single:)
    init = [pm_assign(subj, expr(value_node))]
    if single
      ctx.err = pm_fresh("%pe")
      ctx.key = pm_fresh("%pk")
      init += [pm_assign(ctx.err, pm_str("")), pm_assign(ctx.key, pm_false)]
    end
    [ctx, pm_var(subj), init]
  end

  # いちばん外側の配列・find のパターンが使う deconstruct の結果の置き場（CRuby は1回の照合で1回だけ呼ぶ。| の左右でも）
  def pm_cache(ctx, init, tops)
    return unless tops.any? { |p| pm_cached_deconstruct?(p) }

    ctx.cache = [pm_fresh("%pdf"), pm_fresh("%pdc")]
    init << pm_assign(ctx.cache[0], pm_false)
  end

  def pm_raise(ctx, subj)
    return { t: "raise_c", class: "NoMatchingPatternError", msg: pm_inspect(subj) } unless ctx.single

    msg = pm_msg(pm_inspect(subj), ": ", pm_var(ctx.err))
    { t: "if", cond: pm_var(ctx.key), then: { t: "raise_c", class: "NoMatchingPatternKeyError", msg: },
      else: { t: "raise_c", class: "NoMatchingPatternError", msg: } }
  end

  # `in p if g`・`in p unless g`
  def pm_in_clause(node, v, ctx)
    case node
    when Prism::IfNode, Prism::UnlessNode
      g = expr(node.predicate)
      g = { t: "not", arg: g } if node.is_a?(Prism::UnlessNode)
      { t: "and", lhs: pat(node.statements.body[0], v, ctx, top: true),
        rhs: pm_check(ctx, g, "guard clause does not return true") }
    else pat(node, v, ctx, top: true)
    end
  end

  def pm_unguard(node)
    node.is_a?(Prism::IfNode) || node.is_a?(Prism::UnlessNode) ? node.statements.body[0] : node
  end

  # deconstruct の結果を使い回すいちばん外側のパターン（| と => と定数の中を含む）
  def pm_cached_deconstruct?(node)
    case node
    when Prism::ArrayPatternNode, Prism::FindPatternNode then true
    when Prism::AlternationPatternNode then pm_cached_deconstruct?(node.left) || pm_cached_deconstruct?(node.right)
    when Prism::CapturePatternNode then pm_cached_deconstruct?(node.value)
    when Prism::ParenthesesNode then pm_cached_deconstruct?(pm_paren_body(node))
    else false
    end
  end

  # --- パターン ---

  def pat(node, v, ctx, top: false)
    case node
    when Prism::LocalVariableTargetNode then pm_bind(node, v)
    when Prism::ImplicitNode then pat(node.value, v, ctx, top:)
    when Prism::CapturePatternNode
      { t: "and", lhs: pat(node.value, v, ctx, top:), rhs: pm_bind(node.target, v) }
    when Prism::AlternationPatternNode
      { t: "or", lhs: pat(node.left, v, ctx, top:), rhs: pat(node.right, v, ctx, top:) }
    when Prism::ArrayPatternNode then array_pat(node, v, ctx, top)
    when Prism::FindPatternNode then find_pat(node, v, ctx, top)
    when Prism::HashPatternNode then hash_pat(node, v, ctx)
    when Prism::ParenthesesNode then pat(pm_paren_body(node), v, ctx, top:)
    else value_pat(node, v, ctx)
    end
  end

  def pm_paren_body(node)
    node.body.is_a?(Prism::StatementsNode) && node.body.body.size == 1 ? node.body.body[0] : node.body
  end

  def pm_bind(target, v)
    raise Unsupported, "pattern target #{target.class} (#{loc(target)})" unless target.is_a?(Prism::LocalVariableTargetNode)
    name = target.name.to_s
    pm_seq({ t: cell?(name, target.depth) ? "cassign" : "assign", name:, value: v }, pm_true)
  end

  def pm_regexp_scope(node)
    return unless @re_scope && PM_NON_REGEXP_VALUES.none? { |c| node.is_a?(c) }

    raise Unsupported, "value pattern #{node.class} in a method that reads $~ or $1 (Regexp#=== sets $~) (#{loc(node)})"
  end

  # 値のパターン: `pat === v`。クラス・モジュールの名前は `v.is_a?(C)`（Module#===）
  def value_pat(node, v, ctx)
    cls = pm_class_name(node)
    own = pm_own_case_eq(node, cls, v)
    pm_regexp_scope(node) if own && cls.nil?
    return pm_check(ctx, own, cls ? "#{cls} === " : pm_inspect(pm_value(node)), *(" === " unless cls), pm_inspect(v), " does not return true") if own

    return pm_check(ctx, is_a_of(v, cls, node), "#{cls} === ", pm_inspect(v), " does not return true") if cls

    # `$~`・`$1` を読むスコープでは、Regexp でありうる値のパターン（Regexp#=== が `$~` を書く）を読まない
    # （明示的な `===` の re_setter_check と同じ。リテラルの数・文字列・Symbol・nil・true・false・Range は Regexp でない）
    pm_regexp_scope(node)

    pe = pm_value(node)
    # 式のパターン `^(e)` は1回だけ評価する（理由のメッセージで inspect するために変数に入れる）
    if ctx.single && node.is_a?(Prism::PinnedExpressionNode)
      t = pm_fresh("%pv")
      return pm_seq(pm_assign(t, pe),
                    pm_check(ctx, pm_send(pm_var(t), "===", v), pm_inspect(pm_var(t)), " === ", pm_inspect(v), " does not return true"))
    end
    pm_check(ctx, pm_send(pe, "===", v), pm_shown(node, pe), " === ", pm_inspect(v), " does not return true")
  end

  # CaseEqPass（harness/source_rewrite_case_eq.rb）が名前を変えた、このファイルの `===` の呼び出し。自作の `===` を呼びえないパターンは nil
  def pm_own_case_eq(node, cls, v)
    return nil unless @rewritten && @top_methods.include?(SourceRewrite::CaseEqPass::ASK) && PM_NON_REGEXP_VALUES.none? { |c| node.is_a?(c) }

    name = SourceRewrite::CaseEqPass::NAME
    if cls
      own = @module_defs.key?(cls) ? module_function_names(cls) : class_function_names(cls)
      return own.include?(name) ? { t: "call", name: "#{cls}.#{name}", args: [v] } : nil
    end
    # `^(e)` は、理由のメッセージのためにもう一度評価することになる
    raise Unsupported, "a pinned expression in a program with its own === (#{loc(node)})" if node.is_a?(Prism::PinnedExpressionNode)

    { t: "call", name: SourceRewrite::CaseEqPass::ASK, args: [pm_value(node), v] }
  end

  PM_NON_REGEXP_VALUES = [Prism::IntegerNode, Prism::FloatNode, Prism::RationalNode, Prism::ImaginaryNode, Prism::StringNode,
                          Prism::SymbolNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::RangeNode].freeze

  def pm_class_name(node)
    return nil unless node.is_a?(Prism::ConstantReadNode)
    name = node.name.to_s
    name if IS_A_CLASSES.include?(name) || EXC_CLASSES.include?(name) || @class_names.include?(name) || @module_defs.key?(name)
  end

  def pm_value(node)
    case node
    when Prism::IntegerNode, Prism::FloatNode, Prism::RationalNode, Prism::ImaginaryNode, Prism::StringNode, Prism::SymbolNode,
         Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::RangeNode, Prism::RegularExpressionNode,
         Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::LambdaNode
      expr(node)
    when Prism::PinnedVariableNode then expr(node.variable)
    when Prism::PinnedExpressionNode then expr(node.expression)
    else raise Unsupported, "pattern #{node.class} (#{loc(node)})"
    end
  end

  # 定数つきの配列・Hash のパターン `C[...]`・`C(...)`・`C(k:)` の定数
  def pm_const_check(node, v, ctx)
    return [] if node.constant.nil?

    [value_pat(node.constant, v, ctx)]
  end

  # `v.respond_to?(name)`: 意味論の respond_to? は組み込みの値を扱わないので、name を持つクラスを並べて is_a? で調べる。
  # 組み込みは CRuby 4.0 で deconstruct・deconstruct_keys を持つクラス（意味論にその値がないクラスは is_a? が偽になる。
  # 意味論にメソッドがないもの（Data の deconstruct・Struct の deconstruct_keys など）は呼んだときに意味論の対象外）、
  # ほかはこのファイルで name を定義したクラス（Struct・Data のクラスを含む）とモジュール
  PM_BUILTIN_RESPONDERS = { "deconstruct" => %w[Array MatchData], "deconstruct_keys" => %w[Hash MatchData Time] }.freeze

  def pm_responds(v, name)
    raise Unsupported, "private #{name} (pattern matching calls respond_to?)" if @private_names.include?(name)
    user = @class_nodes.keys.select { |c| class_member_names(@class_nodes[c]).include?(name) || opened_names(c).include?(name) } +
           @module_defs.keys.select { |m| module_method_names(m).include?(name) }
    classes = (PM_BUILTIN_RESPONDERS.fetch(name) + @struct_defs.keys + user).uniq
    classes.map { |c| { t: "is_a", recv: v, class: c } }.reduce { |acc, e| { t: "or", lhs: acc, rhs: e } }
  end

  # `d = v.deconstruct`（Array でなければ TypeError）。合わない（deconstruct を持たない）なら false
  def pm_deconstruct(v, d, ctx, top)
    resp = pm_responds(v, "deconstruct")
    nope = pm_fail(ctx, pm_inspect(v), " does not respond to #deconstruct")
    typed = { t: "if", cond: { t: "is_a", recv: pm_var(d), class: "Array" }, then: pm_true,
              else: { t: "raise_c", class: "TypeError", msg: pm_str("deconstruct must return Array") } }
    if top && ctx.cache
      flag, val = ctx.cache
      # 取れたら true（deconstruct が nil・false を返しても型の検査に進む）、持たなければ理由を覚えて false
      get = { t: "if", cond: pm_var(flag), then: pm_seq(pm_assign(d, pm_var(val)), pm_true),
              else: { t: "if", cond: resp,
                      then: pm_seq(pm_assign(val, pm_send(v, "deconstruct")), pm_assign(flag, pm_true), pm_assign(d, pm_var(val)), pm_true),
                      else: nope } }
      return { t: "and", lhs: get, rhs: typed }
    end
    { t: "if", cond: resp, then: pm_seq(pm_assign(d, pm_send(v, "deconstruct")), typed), else: nope }
  end

  def pm_rest_bind(splat, value)
    # `[a, b,]` の最後の `,` は、名前のない `*` と同じ
    return [] if splat.nil? || splat.is_a?(Prism::ImplicitRestNode) || splat.expression.nil?

    [pm_bind(splat.expression, value)]
  end

  # 要素 e をパターン sub に当てる（変数の束縛はそのまま、ほかは一時変数に入れて読む）
  def pm_elem(sub, e, ctx)
    return pm_bind(sub, e) if sub.is_a?(Prism::LocalVariableTargetNode)

    t = pm_fresh("%pa")
    pm_seq(pm_assign(t, e), pat(sub, pm_var(t), ctx))
  end

  def array_pat(node, v, ctx, top)
    raise Unsupported, "array pattern rest #{node.rest.class} (#{loc(node)})" if node.rest && !node.rest.is_a?(Prism::SplatNode) && !node.rest.is_a?(Prism::ImplicitRestNode)
    d = pm_fresh("%pd")
    dv = pm_var(d)
    pre = node.requireds
    post = node.posts
    n = pre.size + post.size
    len = pm_send(dv, "length")
    len_ok = node.rest ? { t: "binop", op: ">=", lhs: len, rhs: pm_int(n) } : { t: "binop", op: "==", lhs: len, rhs: pm_int(n) }
    steps = pm_const_check(node, v, ctx) + [pm_deconstruct(v, d, ctx, top)]
    steps << pm_check(ctx, len_ok, pm_inspect(dv), " length mismatch (given ", len, ", expected #{n}#{node.rest ? '+' : ''})")
    steps += pre.each_with_index.map { |p, k| pm_elem(p, pm_send(dv, "[]", pm_int(k)), ctx) }
    steps += pm_rest_bind(node.rest, pm_send(dv, "[]", pm_int(pre.size), { t: "binop", op: "-", lhs: len, rhs: pm_int(n) }))
    steps += post.each_with_index.map { |p, k| pm_elem(p, pm_send(dv, "[]", pm_int(k - post.size)), ctx) }
    pm_and(*steps)
  end

  def find_pat(node, v, ctx, top)
    d = pm_fresh("%pd")
    dv = pm_var(d)
    i = pm_fresh("%pi")
    found = pm_fresh("%pf")
    mids = node.requireds
    n = mids.size
    len = pm_send(dv, "length")
    at = ->(k) { pm_send(dv, "[]", { t: "binop", op: "+", lhs: pm_var(i), rhs: pm_int(k) }) }
    # 中のパターンが合わなかった理由は、いつも下の「does not match to find pattern」で上書きされる。CRuby は理由の文をそのつど作るので、
    # 自作の `inspect` が動きうるファイルでは、ここでも作る
    within = PatCtx.new(**ctx.to_h, single: ctx.single && @own_inspect)
    try = pm_and(*mids.each_with_index.map { |p, k| pm_elem(p, at.(k), within) })
    loop = { t: "while",
             cond: { t: "and", lhs: { t: "not", arg: pm_var(found) },
                     rhs: { t: "binop", op: "<=", lhs: pm_var(i), rhs: { t: "binop", op: "-", lhs: len, rhs: pm_int(n) } } },
             body: { t: "if", cond: try, then: pm_assign(found, pm_true),
                     else: pm_assign(i, { t: "binop", op: "+", lhs: pm_var(i), rhs: pm_int(1) }) } }
    binds = pm_rest_bind(node.left, pm_send(dv, "[]", pm_int(0), pm_var(i))) +
            pm_rest_bind(node.right, pm_send(dv, "[]", { t: "binop", op: "+", lhs: pm_var(i), rhs: pm_int(n) },
                                             { t: "binop", op: "-", lhs: len, rhs: { t: "binop", op: "+", lhs: pm_var(i), rhs: pm_int(n) } }))
    search = pm_seq(pm_assign(i, pm_int(0)), pm_assign(found, pm_false), loop,
                    { t: "if", cond: pm_var(found), then: pm_and(*binds),
                      else: pm_fail(ctx, pm_inspect(dv), " does not match to find pattern") })
    steps = pm_const_check(node, v, ctx) + [pm_deconstruct(v, d, ctx, top)]
    steps << pm_check(ctx, { t: "binop", op: ">=", lhs: len, rhs: pm_int(n) },
                      pm_inspect(dv), " length mismatch (given ", len, ", expected #{n}+)")
    steps << search
    pm_and(*steps)
  end

  def hash_pat(node, v, ctx)
    keys = node.elements.map do |a|
      raise Unsupported, "hash pattern element #{a.class} (#{loc(a)})" unless a.is_a?(Prism::AssocNode) && a.key.is_a?(Prism::SymbolNode)
      [symbol_name(a.key), a.value]
    end
    rest = node.rest
    unless rest.nil? || rest.is_a?(Prism::AssocSplatNode) || rest.is_a?(Prism::NoKeywordsParameterNode)
      raise Unsupported, "hash pattern rest #{rest.class} (#{loc(rest)})"
    end
    named_rest = rest.is_a?(Prism::AssocSplatNode) && rest.value
    d = pm_fresh("%ph")
    dv = pm_var(d)
    # CRuby は、キーがあって残り（`**r`・`**nil`。名前のない `**` は残りなしと同じ）がないときだけキーの
    # 配列を渡し、ほかは nil を渡す
    pass_keys = !named_rest && !rest.is_a?(Prism::NoKeywordsParameterNode) && !keys.empty?
    arg = pass_keys ? { t: "array", elems: keys.map { |k, _| pm_sym(k) } } : { t: "nil" }
    typed = { t: "if", cond: { t: "is_a", recv: dv, class: "Hash" }, then: pm_true,
              else: { t: "raise_c", class: "TypeError", msg: pm_str("deconstruct_keys must return Hash") } }
    steps = pm_const_check(node, v, ctx)
    steps << { t: "if", cond: pm_responds(v, "deconstruct_keys"),
               then: pm_seq(pm_assign(d, pm_send(v, "deconstruct_keys", arg)), typed),
               else: pm_fail(ctx, pm_inspect(v), " does not respond to #deconstruct_keys") }
    if keys.empty? && rest.nil?
      steps << pm_check(ctx, pm_send(dv, "empty?"), pm_inspect(dv), " is not empty")
    end
    keys.each do |k, sub|
      steps << pm_check(ctx, pm_send(dv, "key?", pm_sym(k)), "key not found: ", pm_inspect(pm_sym(k)), key: true)
      steps << pm_elem(sub, pm_send(dv, "[]", pm_sym(k)), ctx)
    end
    rest_h = -> { pm_send(dv, "except", *keys.map { |k, _| pm_sym(k) }) }
    if named_rest
      # CRuby は写しからキーを消すので、元の Hash の既定値が残る（`except` は残さない）
      r = pm_fresh("%pr")
      steps << pm_bind(rest.value, pm_seq(pm_assign(r, pm_send(dv, "dup")), *keys.map { |k, _| pm_send(pm_var(r), "delete", pm_sym(k)) }, pm_var(r)))
    elsif rest.is_a?(Prism::NoKeywordsParameterNode)
      r = pm_fresh("%pr")
      steps << pm_seq(pm_assign(r, rest_h.()),
                      pm_check(ctx, pm_send(pm_var(r), "empty?"), "rest of ", pm_inspect(pm_var(r)), " is not empty"))
    end
    pm_and(*steps)
  end
end
