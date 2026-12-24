# frozen_string_literal: true

# 値のわからない Proc を `&` で組み込みのメソッドに渡す `xs.map(&f)` の読み方（docs/decisions/2026-12-24-instance-exec.md。
# ast.rb が読み込む）。信頼する基盤。
#
# 意味論の組み込みのメソッドが受け取るのは書いたブロックだけなので、実行時に受け手と f を見て、`f` が Proc で受け手が組み込みの
# コレクションなら `xs.map { |x| f.call(x) }` を動かす。そうでなければ、もとの `&f` のまま（ユーザーのクラスのメソッドなら渡し、
# 組み込みのメソッドなら意味論の対象外で止まる）。
# ブロックに渡る値の数を、メソッドと受け手のクラスで決めている（CRuby がブロックに渡す値の数と同じ。1つの配列を渡したときの分解と、
# lambda の引数の数の誤りは、`f.call(x)` と同じになる）。Hash は、lambda に渡す値の数がメソッドの作りで変わるので、lambda なら読まない
require_relative "source_rewrite"

module SpinelAst
  # 書いたブロックを、Proc にする形とそのまま渡す形の2通りに読む入れ子の深さ（文面の大きさが2倍ずつ増える）
  DUAL_DEPTH = 2
  BUILTIN_RECEIVERS = %w[Array Hash Range Integer String Enumerator].freeze

  # 値を1つ渡すものと、2つ渡すもの（受け取った `&b` を渡す BlockPass と同じ表に、ブロックつきでしか読まないものを足す）
  PASS_ONE = (SourceRewrite::BlockPass::ONE + %i[each_pair each_slice each_cons]).map(&:to_s).freeze
  PASS_TWO = (SourceRewrite::BlockPass::TWO + %i[each_with_object]).map(&:to_s).freeze
  # 値を1つ渡すもので、Hash だけは2つ渡すもの
  PASS_PAIR = %w[select filter reject select! filter! reject! delete_if keep_if].freeze
  # Hash でも、値を1つだけ渡すと決まっているもの
  PASS_ITEM = %w[each_key each_value transform_values transform_keys].freeze
  # 受け手のクラスで渡す値の数が決まるもの: 名前 => [引数の数, クラス => 値の数]
  PASS_BY_CLASS = {
    "find_all" => [0..0, { "Array" => 1, "Range" => 1 }], "fetch" => [1..2, { "Array" => 1 }], "fill" => [0..2, { "Array" => 1 }],
    "delete" => [1..1, { "Array" => 1 }], "zip" => [1..4, { "Array" => 1 }], "to_h" => [0..0, { "Array" => 1, "Range" => 1 }], "uniq!" => [0..0, { "Array" => 1 }],
    "slice_when" => [0..0, { "Array" => 2 }], "chunk_while" => [0..0, { "Array" => 2 }], "bsearch" => [0..0, { "Array" => 1 }], "minmax" => [0..0, { "Array" => 2 }],
    "sort!" => [0..0, { "Array" => 2 }], "transform_keys!" => [0..0, { "Hash" => 1 }], "transform_values!" => [0..0, { "Hash" => 1 }], "gsub" => [1..1, { "String" => 1 }], "sub" => [1..1, { "String" => 1 }],
    "gsub!" => [1..1, { "String" => 1 }], "sub!" => [1..1, { "String" => 1 }], "bytes" => [0..0, { "String" => 1 }], "chars" => [0..0, { "String" => 1 }],
    "each_codepoint" => [0..0, { "String" => 1 }], "match" => [1..1, { "String" => 1 }], "split" => [0..2, { "String" => 1 }], "lines" => [0..0, { "String" => 1 }]
  }.freeze
  # Array のメソッドで、ブロックが引数の多い lambda なら、渡す配列を分解するもの: [分解しない arity, 配列の大きさ]
  PASS_SPREAD = { "to_h" => ->(_) { [[1, -1], 2] }, "zip" => ->(n) { [[1, 0, *(-9..-1)], n + 1] } }.freeze
  # 渡したブロックを使わないもの
  PASS_UNUSED = {
    "Array" => %w[first size length include? insert push append pack take drop slice flatten compact entries to_a union values_at join reverse rotate concat],
    "Hash" => %w[first size length key? has_key? include? member? slice except store keys values to_a values_at],
    "String" => %w[size length include? match? upcase downcase reverse],
    "Range" => %w[include? size],
  }.freeze
  PASS_CLASSES = %w[Array Range Integer String].freeze

  module_function

  # MethodPass（source_rewrite_methods.rb）が書く `K.instance_method(__sr_own = :f).bind_call(o, …)`。受け手のクラスで f を探さず、
  # super と同じく `K#f` を呼ぶ。引数の形は、もとのプログラムに書いてある `instance_method` と区別するための印
  def owned_call?(node)
    m = node.receiver
    return false unless @rewritten && node.name == :bind_call && m.is_a?(Prism::CallNode) && m.name == :instance_method

    mark = m.arguments&.arguments&.first
    mark.is_a?(Prism::LocalVariableWriteNode) && mark.name == :"#{SourceRewrite::PREFIX}own"
  end

  def owned_call(node)
    k, f = node.receiver.receiver.name.to_s, node.receiver.arguments.arguments[0].value.unescaped
    raise Unsupported, "bind_call with a block (#{loc(node)})" if node.block
    raise Unsupported, "bind_call of a method that uses the block (#{loc(node)})" if super_uses_block?(k, f)

    { t: "call", name: "#{k}##{f}", args: call_args(node) }
  end

  # recv・args・pe は読んだもの。もとの形 `recv.name(args, &pe)` を後に置く。読み替えられない名前なら nil
  def block_pass(node, name, recv, args, pe)
    return nil if node.safe_navigation?

    return pass_by_class(name, recv, args, pe) if PASS_BY_CLASS[name]&.first&.cover?(args.size) || PASS_UNUSED.values.any? { _1.include?(name) } || PASS_SELF.include?(name)
    return nil unless (PASS_ONE + PASS_TWO + PASS_PAIR).include?(name) && (BLOCK_SENDS.include?(name) || BUILTIN_ENUM_SENDS.include?(name))
    return nil unless args.empty? || BUILTIN_ENUM_SENDS.include?(name) || BLOCK_SENDS_WITH_ARGS.include?(name)
    return nil if OPEN_CLASSES.keys.any? { |c| @class_nodes[c] && class_member_names(@class_nodes[c]).include?(name) }

    @pass_id += 1
    var = ->(x) { { t: "var", name: "%bp#{@pass_id}#{x}" } }
    r, k = var["r"], var["k"]
    xs = args.each_index.map { var["a#{_1}"] }
    is_a = ->(e, c) { { t: "is_a", recv: e, class: c } }
    call = lambda do |n, &body|
      ps = (0...n).map { var["x#{_1}"] }
      names = ps.map { _1[:name] }
      { t: "send_block", recv: r, name:, args: xs, params: names, locals: names + (body ? %w[__bp_x __bp_y] : []), body: body ? body[*ps] : { t: "send", recv: k, name: "call", args: ps } }
    end
    any = ->(e, cs) { cs.map { is_a[e, _1] }.reduce { |a, b| { t: "or", lhs: a, rhs: b } } }
    plain = any[r, PASS_CLASSES + (PASS_ITEM.include?(name) ? %w[Hash] : [])]
    # `3.times.map(&f)`・`xs.each_slice(2).map(&f)`: 組み込みのコレクションから作った、値を1つ渡すと決まっている Enumerator。
    # もとの受け手が Enumerator なら、渡す値の数が文面から決まらない（`xs.each_with_index.each`）
    from = node.receiver
    source = nil
    if from.is_a?(Prism::CallNode) && from.block.nil? && (PASS_ONE - %w[each_pair]).include?(from.name.to_s) && !PASS_TWO.include?(name) && recv[:t] == "send" && recv[:recv]
      s = var["s"]
      source = [s, recv[:recv]]
      recv = recv.merge(recv: s)
      plain = { t: "or", lhs: plain, rhs: { t: "and", lhs: is_a[r, "Enumerator"], rhs: any[s, PASS_CLASSES] } }
    end
    hash = { t: "and", lhs: is_a[r, "Hash"], rhs: { t: "not", arg: { t: "send", recv: k, name: "lambda?", args: [] } } }
    n = PASS_TWO.include?(name) ? 2 : 1
    rest = { t: "send_proc", recv: r, name:, args: xs, block: k }
    other = pass_other(name, r, k, xs, plain, call, rest)
    body = { t: "if", cond: { t: "not", arg: is_a[k, "Proc"] }, then: other,
             else: { t: "if", cond: plain, then: call[n], else: { t: "if", cond: hash, then: call[PASS_PAIR.include?(name) ? 2 : n], else: rest } } }
    [source, [r, recv], *xs.zip(args), [k, pe]].compact.reverse.reduce(body) do |acc, (v, e)|
      { t: "seq", first: { t: "assign", name: v[:name], value: e }, second: acc }
    end
  end

  # Object のメソッドで、受け手をブロックに渡すもの
  PASS_SELF = %w[tap then yield_self].freeze

  # 受け手のクラスごとに、渡す値の数が違うか、ブロックを使わない組み込みのメソッド
  def pass_by_class(name, recv, args, pe)
    return nil if @class_methods.include?(name) && PASS_SELF.include?(name)
    return nil if OPEN_CLASSES.keys.any? { |c| @class_nodes[c] && class_member_names(@class_nodes[c]).include?(name) }

    @pass_id = (@pass_id || 0) + 1
    var = ->(x) { { t: "var", name: "%bp#{@pass_id}#{x}" } }
    r, k = var["r"], var["k"]
    xs = args.each_index.map { var["a#{_1}"] }
    rest = { t: "send_proc", recv: r, name:, args: xs, block: k }
    is_a = ->(e, c) { { t: "is_a", recv: e, class: c } }
    body =
      if PASS_SELF.include?(name)
        return nil if args.any?

        done = ->(v) { name == "tap" ? { t: "seq", first: v, second: r } : v }
        out = { t: "if", cond: is_a[k, "Proc"], then: done[{ t: "send", recv: k, name: "call", args: [r] }], else: rest }
        if (sym = symbol_calls(k, false))
          out = { t: "if", cond: is_a[k, "Symbol"], then: done[sym[r]], else: out }
        end
        out
      else
        plain = ->(extra) { { t: "send#{extra}", recv: r, name:, args: xs } }
        ns = PASS_BY_CLASS[name]&.then { |sizes, by| sizes.cover?(args.size) ? by : {} } || {}
        # fetch の既定値は、ブロックがあれば使わない
        one = name == "fetch" && xs.size == 2 ? ->(extra) { plain[extra].merge(args: extra.empty? ? xs : xs[0, 1]) } : plain
        arms = ns.map { |c, n| [c, yielded(k, n, one, rest, spread: c == "Array" ? PASS_SPREAD[name]&.call(args.size) : nil)] }
        # Hash の fetch と delete は、キーがないときだけブロックにキーを渡す
        if (name == "delete" && xs.size == 1) || name == "fetch"
          missing = { t: "and", lhs: is_a[k, "Proc"], rhs: { t: "not", arg: { t: "send", recv: r, name: "key?", args: xs[0, 1] } } }
          known = { t: "or", lhs: is_a[k, "Proc"], rhs: is_a[k, "NilClass"] }
          arms << ["Hash", { t: "if", cond: missing, then: { t: "send", recv: k, name: "call", args: xs[0, 1] }, else: { t: "if", cond: known, then: plain[""], else: rest } }]
        end
        callable = %w[NilClass Proc Symbol Hash].map { is_a[k, _1] }.reduce { |a, b| { t: "or", lhs: a, rhs: b } }
        PASS_UNUSED.each { |c, ms| arms << [c, { t: "if", cond: callable, then: plain[""], else: rest }] if ms.include?(name) }
        arms.reverse.reduce(rest) { |acc, (c, e)| { t: "if", cond: is_a[r, c], then: e, else: acc } }
      end
    [[r, recv], *xs.zip(args), [k, pe]].reverse.reduce(body) { |acc, (v, e)| { t: "seq", first: { t: "assign", name: v[:name], value: e }, second: acc } }
  end

  # `&f` の f が Proc でないとき。nil ならブロックなしの呼び出し、Symbol なら `{ |x| x.sym }`、Hash なら `{ |x| h[x] }`（1つの値を渡すもの）。
  # 意味論には、名前が値で決まる呼び出しがない。ファイルに書いてある Symbol と文字列から名前の候補を作り、実行時の値と比べて呼び分ける。
  # どの候補でもなければ意味論の対象外で止まる
  def pass_other(name, r, k, xs, plain, call, rest)
    built_in = { t: "or", lhs: plain, rhs: { t: "is_a", recv: r, class: "Hash" } }
    bare = { t: "send", recv: r, name:, args: xs }
    out = { t: "if", cond: { t: "and", lhs: { t: "is_a", recv: k, class: "NilClass" }, rhs: built_in }, then: bare, else: rest }
    two = SYM_BLOCK_TWO.include?(name)
    return out if PASS_TWO.include?(name) && !two

    unless two
      out = { t: "if", cond: { t: "and", lhs: { t: "is_a", recv: k, class: "Hash" }, rhs: plain }, then: call[1] { |x| { t: "send", recv: k, name: "[]", args: [x] } }, else: out }
    end
    body = symbol_calls(k, two) or return out
    { t: "if", cond: { t: "and", lhs: { t: "is_a", recv: k, class: "Symbol" }, rhs: plain }, then: call[two ? 2 : 1] { |*ps| body[*ps] }, else: out }
  end

  NO_SYMBOL = { t: "send", recv: { t: "nil" }, name: "%oom:a Symbol passed with & whose name is not in the source", args: [] }.freeze

  # 名前の候補と、`__bp_x.sym`（two なら `__bp_x.sym(__bp_y)`）を読んだ式
  def symbol_arms(two)
    pass_symbols.filter_map do |sym|
      src = "__bp_x = __bp_y = nil; __bp_x.#{sym}#{"(__bp_y)" if two}"
      c = Prism.parse(src)
      c = c.value.statements.body[1] if c.success?
      next unless c.is_a?(Prism::CallNode) && c.name.to_s == sym && c.receiver.is_a?(Prism::LocalVariableReadNode)

      [sym, expr(c)]
    rescue Unsupported
      nil
    end
  end

  # Symbol の k で、値 x（と y）に `x.sym`（`x.sym(y)`）を呼ぶ式を作る手続き。候補がなければ nil
  def symbol_calls(k, two)
    arms = symbol_arms(two)
    return nil if arms.empty?

    lambda do |x, y = nil|
      arms.reverse.reduce(NO_SYMBOL) do |acc, (sym, e)|
        inner = [["__bp_y", y], ["__bp_x", x]].reduce(e) { |b, (n, v)| v ? { t: "seq", first: { t: "assign", name: n, value: v }, second: b } : b }
        { t: "if", cond: { t: "binop", op: "==", lhs: k, rhs: { t: "sym", v: sym } }, then: inner, else: acc }
      end
    end
  end

  # f を定義しているか継承しているこのファイルのクラスと、見つかる def（継承の下のクラスが先）。文面から決められなければ nil
  def user_defs(name)
    @user_defs ||= {}
    return @user_defs[name] if @user_defs.key?(name)

    found = {}
    ok = @class_nodes.keys.all? do |k|
      c, seen = k, []
      while c && !seen.include?(c) && (n = @class_nodes[c])
        seen << c
        body = class_body(n)
        defs = body.grep(Prism::DefNode).select { |d| d.receiver.nil? && d.name.to_s == name }
        break defs = nil if defs.size > 1
        break if defs.any?

        mods = body_includes(body).select { |m| @module_defs.key?(m) && module_method_names(m).include?(name) }
        break defs = nil if mods.any?

        c = @class_parents[c]
      end
      next false if defs.nil? && n

      found[k] = [defs[0], seen.size] if n && defs&.any?
      true
    rescue Unsupported
      false
    end
    depth = ->(k) { d = 0; (d += 1; k = @class_parents[k]) while k && d < 50; d }
    @user_defs[name] = ok ? found.sort_by { |k, _| [-depth[k], k] }.to_h { |k, (d, _)| [k, d] } : nil
  end

  # def が yield でブロックに渡す値の数。使わなければ 0、決まらなければ nil
  def yield_size(d)
    return nil if d.parameters&.block || (d.body && contains_super?(d.body))

    sizes = []
    queue = [d.body].compact
    while (n = queue.shift)
      next if n.is_a?(Prism::DefNode)

      if n.is_a?(Prism::YieldNode)
        as = n.arguments&.arguments || []
        return nil if as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }

        sizes << as.size
      end
      queue.concat(n.compact_child_nodes)
    end
    sizes.uniq.size > 1 ? nil : sizes[0] || 0
  end

  # `v.f(args, &k)`・`f(args, &k)` の f が、yield でブロックを呼ぶこのファイルのメソッドのとき。値の数 n が決まっているものだけ、
  # `v.f(args) { |x| k.call(x) }` に読む。recv がなければトップレベルのメソッド
  def yield_pass(name, recv, args, pe, node)
    return nil if node.safe_navigation?

    arms = if recv
             users = user_defs(name) or return nil
             users.map { |c, d| [c, d.parameters&.block ? nil : yield_size(d), d] }
           else
             ds = @top_stmts.grep(Prism::DefNode).select { |d| d.receiver.nil? && d.name.to_s == name }
             [[nil, ds.size == 1 ? yield_size(ds[0]) : nil, ds[0]]]
           end
    ds = arms.map { _1[2] }.compact.select { |d| d.parameters&.block }
    return nil if arms.none? { |_, n, _| n } && !(pe[:t] != "proc" && callable_values? && ds.any? && ds.all? { |d| one_value_block?(d) })

    @pass_id = (@pass_id || 0) + 1
    var = ->(x) { { t: "var", name: "%bp#{@pass_id}#{x}" } }
    r, k = var["r"], var["k"]
    xs = args.each_index.map { var["a#{_1}"] }
    vars = [*([r, recv] if recv)].each_slice(2).to_a + xs.zip(args) + [[k, pe]]
    plain = ->(extra) { recv ? { t: "send#{extra}", recv: r, name:, args: xs } : { t: "call#{extra}", name:, args: xs } }
    rest = plain["_proc"].merge(block: blk_value(k, ds))
    others = recv ? (block_pass(node, name, r, xs, k) || rest) : rest
    body = arms.reverse.reduce(others) do |acc, (c, n, _)|
      e = n ? yielded(k, n, plain, rest) : rest
      c ? { t: "if", cond: { t: "is_a", recv: r, class: c }, then: e, else: acc } : e
    end
    vars.reverse.reduce(body) { |acc, (v, e)| { t: "seq", first: { t: "assign", name: v[:name], value: e }, second: acc } }
  end

  # `&k` で `&blk` を受け取る定義 ds に渡す式。Symbol の k は `->(x) { x.sym }`、Hash の k は `k.to_proc` にする。
  # `:sym.to_proc` は呼び方で引数の数が変わるので、どの定義も blk をいつも値1つで呼ぶときだけ。ほかは k のまま
  def blk_value(k, ds)
    return k unless ds.any? && ds.all? { |d| one_value_block?(d) } && callable_values?

    out = { t: "if", cond: { t: "is_a", recv: k, class: "Hash" }, then: { t: "send", recv: k, name: "to_proc", args: [] }, else: k }
    procs = symbol_procs(k) or return out
    { t: "if", cond: { t: "is_a", recv: k, class: "Symbol" }, then: procs, else: out }
  end

  # Proc でない値を `&` で渡しうるか。Symbol も Hash も文面になければ、読み替えない
  def callable_values?
    pass_symbols
    @pass_callable
  end

  def symbol_procs(k)
    arms = symbol_arms(false)
    return nil if arms.empty?

    arms.reverse.reduce(NO_SYMBOL) do |acc, (sym, e)|
      { t: "if", cond: { t: "binop", op: "==", lhs: k, rhs: { t: "sym", v: sym } }, then: { t: "proc", lambda: true, params: ["__bp_x"], captures: [], body: e }, else: acc }
    end
  end

  # def の `&blk` の使い方が、値1つの呼び出し・nil かどうか・値を1つ渡す組み込みのメソッドへの `&blk` だけか
  def one_value_block?(d)
    b = d.parameters&.block&.name or return false
    ok = true
    visit = lambda do |n, up|
      if n.is_a?(Prism::LocalVariableReadNode) && n.name == b
        ok &&= case up
               when Prism::CallNode
                 as = up.arguments&.arguments || []
                 up.receiver.equal?(n) && (%i[nil? !].include?(up.name) || (%i[call () [] yield ===].include?(up.name) && as.size == 1 && !as[0].is_a?(Prism::SplatNode) && !as[0].is_a?(Prism::KeywordHashNode)))
               when Prism::BlockArgumentNode then @one_value_pass
               when Prism::IfNode, Prism::UnlessNode then up.predicate.equal?(n)
               end
      elsif n.is_a?(Prism::YieldNode)
        as = n.arguments&.arguments || []
        ok &&= as.size == 1 && !as[0].is_a?(Prism::SplatNode) && !as[0].is_a?(Prism::KeywordHashNode)
      elsif n.respond_to?(:name) && n.name == b && n.class.name.match?(/LocalVariable/)
        ok = false
      elsif n.is_a?(Prism::DefNode) || n.is_a?(Prism::ForwardingSuperNode) || n.is_a?(Prism::SuperNode)
        ok = false
      end
      if n.is_a?(Prism::CallNode) && n.block.is_a?(Prism::BlockArgumentNode)
        @one_value_pass = n.receiver && PASS_ONE.include?(n.name.to_s) && !@class_methods.include?(n.name.to_s)
      end
      n.compact_child_nodes.each { |c| visit[c, n] }
    end
    d.body && visit[d.body, d]
    ok ? true : false
  end

  # k は Proc、x は渡す配列。lambda で arity が spread の一覧になければ、大きさ size の x を分解して渡す
  def spread_call(k, x, spread)
    whole, size = spread
    send = ->(e, m, as = []) { { t: "send", recv: e, name: m, args: as } }
    int = ->(i) { { t: "int", v: i.to_s } }
    eq = ->(a, b) { { t: "binop", op: "==", lhs: a, rhs: b } }
    one = whole.map { |a| eq[send[k, "arity"], int[a]] }.reduce({ t: "not", arg: send[k, "lambda?"] }) { |a, b| { t: "or", lhs: a, rhs: b } }
    sized = { t: "and", lhs: { t: "is_a", recv: x, class: "Array" }, rhs: eq[send[x, "size"], int[size]] }
    stop = send[{ t: "nil" }, "%oom:a lambda passed with & to a method that spreads an array of another size"]
    { t: "if", cond: one, then: send[k, "call", [x]], else: { t: "if", cond: sized, then: send[k, "call", (0...size).map { |i| send[x, "[]", [int[i]]] }], else: stop } }
  end

  def yielded(k, n, plain, rest, spread: nil)
    xs = (0...n).map { |i| { t: "var", name: "#{k[:name]}x#{i}" } }
    names = xs.map { _1[:name] }
    blk = ->(body, more = []) { plain["_block"].merge(params: names, locals: names + more, body:) }
    out = rest
    out = { t: "if", cond: { t: "is_a", recv: k, class: "Hash" }, then: blk[{ t: "send", recv: k, name: "[]", args: xs }], else: out } if n == 1
    if [1, 2].include?(n) && (body = symbol_calls(k, n == 2))
      out = { t: "if", cond: { t: "is_a", recv: k, class: "Symbol" }, then: blk[body[*xs], %w[__bp_x __bp_y]], else: out }
    end
    out = { t: "if", cond: { t: "is_a", recv: k, class: "Proc" }, then: blk[spread ? spread_call(k, xs[0], spread) : { t: "send", recv: k, name: "call", args: xs }], else: out }
    { t: "if", cond: { t: "is_a", recv: k, class: "NilClass" }, then: plain[""], else: out }
  end

  # `v.f(args) { … }` で、このファイルのどこかの f が `&blk` を受け取るとき。意味論の組み込みのメソッドと、yield でブロックを呼ぶ
  # メソッドにはブロックのまま、`&blk` を受け取るメソッドには Proc にして渡す。受け手のクラスは実行時に見る。読み替えないなら nil
  def dual_block(node)
    name = node.name.to_s
    return nil if node.receiver.nil? || node.receiver.is_a?(Prism::SelfNode) || !node.block.is_a?(Prism::BlockNode) || class_receiver?(node.receiver) || self_function(node)
    return nil if node.safe_navigation?
    return nil unless @blk_methods.include?(name) && (@dual_depth || 0) < DUAL_DEPTH
    return nil if chunk_enum?(node) || lazy_block_op?(node) || keyword_args?(node) || step_kw?(node)
    return nil if BINOPS.include?(name) || %w[puts p].include?(name)

    users = user_defs(name) or return nil
    built_in = (BUILTIN_ENUM_SENDS.include?(name) || BLOCK_SENDS.include?(name)) &&
               (node.arguments.nil? || BUILTIN_ENUM_SENDS.include?(name) || BLOCK_SENDS_WITH_ARGS.include?(name)) &&
               OPEN_CLASSES.keys.none? { |c| @class_nodes[c] && class_member_names(@class_nodes[c]).include?(name) }
    return nil unless built_in || users.values.any? { |d| d.parameters&.block.nil? }

    @pass_id = (@pass_id || 0) + 1
    @dual_depth = (@dual_depth || 0) + 1
    begin
      recv = expr(node.receiver)
      args = call_args(node)
      r = { t: "var", name: "%bp#{@pass_id}r" }
      xs = args.each_index.map { { t: "var", name: "%bp#{@pass_id}a#{_1}" } }
      b = block(node.block)
      raw = { t: "send_block", recv: r, name:, args: xs, params: b[:params], locals: b[:locals], body: b[:body] }
      passed =
        begin
          { t: "send_proc", recv: r, name:, args: xs, block: proc_lit(node.block, false, block_lit: true) }
        rescue Unsupported
          # 本体の yield など、Proc にすると読めないもの。`&blk` を受け取るメソッドに来たら対象外で止まる
          { t: "send", recv: { t: "nil" }, name: "%oom:a block that cannot be read as a Proc, passed to a method with a &block parameter", args: [] }
        end
    ensure
      @dual_depth -= 1
    end
    last = built_in ? BUILTIN_RECEIVERS.map { { t: "is_a", recv: r, class: _1 } }.reduce { |a, c| { t: "or", lhs: a, rhs: c } } : { t: "false" }
    cond = users.to_a.reverse.reduce(last) do |acc, (k, d)|
      { t: "if", cond: { t: "is_a", recv: r, class: k }, then: { t: d.parameters&.block.nil? ? "true" : "false" }, else: acc }
    end
    body = { t: "if", cond:, then: raw, else: passed }
    [[r, recv], *xs.zip(args)].reverse.reduce(body) { |acc, (v, e)| { t: "seq", first: { t: "assign", name: v[:name], value: e }, second: acc } }
  rescue Unsupported
    # ブロックのままでは読めない本体（中の self が替わるものなど）は、Proc にするだけの形で読む
    nil
  end

  # 値になりうる Symbol の名前
  def pass_symbols
    @pass_symbols ||= begin
      names = []
      queue = [@pass_root]
      @pass_callable = false
      while (n = queue.shift)
        @pass_callable ||= [Prism::SymbolNode, Prism::InterpolatedSymbolNode, Prism::HashNode, Prism::KeywordHashNode].any? { n.is_a?(_1) } || (n.is_a?(Prism::CallNode) && %i[to_sym intern to_h].include?(n.name))
        names << n.unescaped if (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && n.unescaped.valid_encoding? && n.unescaped.match?(/\A[a-z_]\w*[?!]?\z/)
        queue.concat(n.compact_child_nodes)
      end
      names = names.uniq
      names.size > 24 ? [] : names
    end
  end
end
