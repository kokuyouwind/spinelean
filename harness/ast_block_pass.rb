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
    "find_all" => [0..0, { "Array" => 1, "Range" => 1, "Hash" => 1 }],
    "chunk" => [0..0, { "Array" => 1 }], "bsearch_index" => [0..0, { "Array" => 1 }], "grep" => [1..1, { "Array" => 1 }], "grep_v" => [1..1, { "Array" => 1 }], "codepoints" => [0..0, { "String" => 1 }],
    "combination" => [1..1, { "Array" => 1 }], "permutation" => [0..1, { "Array" => 1 }], "repeated_combination" => [1..1, { "Array" => 1 }],
    "repeated_permutation" => [1..1, { "Array" => 1 }], "cycle" => [0..1, { "Array" => 1, "Range" => 1 }],
    "scan" => [1..1, { "String" => 1 }], "with_index" => [0..1, { "Enumerator" => 2 }], "with_object" => [1..1, { "Enumerator" => 2 }],
    "synchronize" => [0..0, { "Thread::Mutex" => 0 }], "fetch" => [1..2, { "Array" => 1 }], "fill" => [0..2, { "Array" => 1 }],
    "delete" => [1..1, { "Array" => 1 }], "zip" => [1..4, { "Array" => 1 }], "to_h" => [0..0, { "Array" => 1, "Range" => 1, "Hash" => 2 }], "uniq!" => [0..0, { "Array" => 1 }],
    "slice_when" => [0..0, { "Array" => 2 }], "chunk_while" => [0..0, { "Array" => 2 }], "bsearch" => [0..0, { "Array" => 1 }], "minmax" => [0..0, { "Array" => 2, "Range" => 2 }],
    "max" => [0..1, { "Array" => 2, "Range" => 2 }], "min" => [0..1, { "Array" => 2, "Range" => 2 }], "sort!" => [0..0, { "Array" => 2 }], "transform_keys!" => [0..0, { "Hash" => 1 }], "transform_values!" => [0..0, { "Hash" => 1 }], "gsub" => [1..1, { "String" => 1 }], "sub" => [1..1, { "String" => 1 }],
    "gsub!" => [1..1, { "String" => 1 }], "sub!" => [1..1, { "String" => 1 }], "bytes" => [0..0, { "String" => 1 }], "chars" => [0..0, { "String" => 1 }],
    "each_codepoint" => [0..0, { "String" => 1 }], "grapheme_clusters" => [0..0, { "String" => 1 }], "match" => [1..1, { "String" => 1 }], "split" => [0..2, { "String" => 1 }], "lines" => [0..1, { "String" => 1 }]
  }.freeze
  # Array のメソッドで、ブロックが引数の多い lambda なら、渡す配列を分解するもの: [分解しない arity, 配列の大きさ]
  PASS_SPREAD = { "to_h" => ->(_) { [[1, -1], 2] }, "zip" => ->(n) { [[1, 0, *(-9..-1)], n + 1] } }.freeze
  # 渡したブロックを使わないもの
  PASS_UNUSED = {
    "Array" => %w[first size length include? insert push append pack take drop slice flatten compact entries to_a union values_at join reverse rotate concat dig at transpose],
    "Hash" => %w[first entries size length key? has_key? include? member? slice except store keys values to_a values_at dig take drop],
    "String" => %w[size length include? match? upcase downcase reverse delete],
    "Range" => %w[include? size],
  }.freeze
  # Hash で、引数が2つの lambda には、キーと値を分けて渡すもの（ほかは組の配列を1つ渡す）
  PASS_ENTRY = %w[map collect find detect].freeze
  # そのうち、引数が2つの Method（`&method(:f)`）には分けずに渡すもの。lambda と見分けられないので、Method があれば読まない
  PASS_FOUND = %w[find detect].freeze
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
  def block_pass(node, name, recv, args, pe, own: true)
    return nil if node.safe_navigation?

    return pass_by_class(name, recv, args, pe) if PASS_BY_CLASS[name]&.first&.cover?(args.size) || PASS_UNUSED.values.any? { _1.include?(name) } || PASS_SELF.include?(name)
    return nil unless (PASS_ONE + PASS_TWO + PASS_PAIR).include?(name) && (BLOCK_SENDS.include?(name) || BUILTIN_ENUM_SENDS.include?(name))
    return nil unless args.empty? || BUILTIN_ENUM_SENDS.include?(name) || BLOCK_SENDS_WITH_ARGS.include?(name)
    return nil if OPEN_CLASSES.keys.any? { |c| opened_names(c).include?(name) }

    @pass_id += 1
    var = ->(x) { { t: "var", name: "%bp#{@pass_id}#{x}" } }
    r, k = var["r"], var["k"]
    xs = args.each_index.map { var["a#{_1}"] }
    is_a = ->(e, c) { { t: "is_a", recv: e, class: c } }
    call = lambda do |n, &body|
      ps = (0...n).map { var["x#{_1}"] }
      names = ps.map { _1[:name] }
      block_twin({ t: "send_block", recv: r, name:, args: xs, params: names, locals: names + (body ? %w[__bp_x __bp_y] : []), body: body ? body[*ps] : { t: "send", recv: k, name: "call", args: ps } })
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
    hash = is_a[r, "Hash"]
    n = PASS_TWO.include?(name) ? 2 : 1
    rest = pass_builtin(name, r, k, xs, { t: "send_proc", recv: r, name:, args: xs, block: k })
    other = pass_other(name, r, k, xs, plain, call, rest)
    entry = PASS_PAIR.include?(name) ? call[2] : call[n]
    if PASS_ENTRY.include?(name)
      two = PASS_FOUND.include?(name) && method_values? ? rest : call[2]
      entry = { t: "if", cond: { t: "and", lhs: { t: "send", recv: k, name: "lambda?", args: [] }, rhs: arity(k, 2) }, then: two, else: entry }
    end
    # Enumerator と、このファイルの Enumerable のクラス。渡る値の数がわからないので、k の引数の数に合わせて受け取る
    if args.empty? && (n == 1 || PASS_PAIR.include?(name))
      single = one_value_each?
      others = { t: "or", lhs: is_a[r, "Enumerator"], rhs: is_a[r, "Enumerable"] }
      if single && (sym = symbol_calls(k, false))
        other = { t: "if", cond: { t: "and", lhs: { t: "is_a", recv: k, class: "Symbol" }, rhs: { t: "and", lhs: is_a[r, "Enumerable"], rhs: { t: "not", arg: { t: "or", lhs: { t: "or", lhs: plain, rhs: hash }, rhs: is_a[r, "Enumerator"] } } } }, then: call[1] { |x| sym[x] }, else: other }
      end
      many = from.is_a?(Prism::CallNode) && from.block.nil? && %i[each_with_index with_index].include?(from.name) && !@class_methods.include?(from.name.to_s) ? pair_lambda(name, k, call, rest) : rest
      rest = { t: "if", cond: others, then: by_arity(k, call, many, one: single && { t: "not", arg: is_a[r, "Enumerator"] }), else: rest }
    end
    # ブロックがなければ、引数の数が合わなくても、回すまで例外にならない Enumerator になる（ast.rb の `%oom:… with arguments` と同じ）
    if %w[each_with_index each_entry].include?(name) ? !args.empty? : name == "detect" && args.size > 1
      other = { t: "if", cond: is_a[k, "NilClass"], then: { t: "send", recv: { t: "nil" }, name: "%oom:#{name} with arguments", args: [] }, else: other }
    end
    body = { t: "if", cond: { t: "not", arg: is_a[k, "Proc"] }, then: other,
             else: { t: "if", cond: plain, then: call[n], else: { t: "if", cond: hash, then: entry, else: rest } } }
    # 同じ名前のメソッドを自分で定義したクラスには、k をそのまま渡す（`&b` で受け取るかもしれない）
    if own && @class_methods.include?(name)
      cs = user_defs(name)&.keys || @class_nodes.keys.select { |c| body_includes(class_body(@class_nodes[c])).include?("Enumerable") }
      body = cs.reduce(body) { |acc, c| { t: "if", cond: is_a[r, c], then: { t: "send_proc", recv: r, name:, args: xs, block: k }, else: acc } }
    end
    [source, [r, recv], *xs.zip(args), [k, pass_value(k, pe)]].compact.reverse.reduce(body) do |acc, (v, e)|
      { t: "seq", first: { t: "assign", name: v[:name], value: e }, second: acc }
    end
  end

  def arity(k, n) = { t: "binop", op: "==", lhs: { t: "send", recv: k, name: "arity", args: [] }, rhs: { t: "int", v: n.to_s } }

  # 渡る値の数がわからないブロックで、Proc の k を呼ぶ。引数が1つか2つの proc は、同じ数の引数で受け取って渡せば、分解のしかたも同じになる。
  # one は、値がいつも1つだとわかる条件の式（わからなければ nil）
  def by_arity(k, call, rest, one: nil)
    loose = { t: "not", arg: { t: "send", recv: k, name: "lambda?", args: [] } }
    out = one ? { t: "if", cond: one, then: call[1], else: rest } : rest
    return out if trailing_comma?

    { t: "if", cond: { t: "and", lhs: loose, rhs: arity(k, 2) }, then: call[2],
      else: { t: "if", cond: { t: "and", lhs: loose, rhs: { t: "or", lhs: arity(k, 1), rhs: arity(k, 0) } }, then: call[1], else: out } }
  end

  # 値を2つ渡す Enumerator（`xs.each_with_index.map(&f)`）で、lambda の k を呼ぶ。2つに分けたまま渡すメソッドと、組にまとめて渡す
  # （引数が2つなら分解される）メソッドがある
  def pair_lambda(name, k, call, rest)
    two = { t: "if", cond: { t: "send", recv: k, name: "lambda?", args: [] }, then: call[2], else: rest }
    return two if PAIR_SPLIT.include?(name)
    return rest unless PAIR_WHOLE.include?(name)

    { t: "if", cond: { t: "and", lhs: { t: "send", recv: k, name: "lambda?", args: [] }, rhs: arity(k, 2) }, then: method_values? ? rest : call[2],
      else: { t: "if", cond: { t: "and", lhs: { t: "send", recv: k, name: "lambda?", args: [] }, rhs: arity(k, 1) }, then: call[1], else: rest } }
  end

  PAIR_SPLIT = %w[map collect flat_map collect_concat filter_map find_index any? all? none? one? count each take_while uniq].freeze
  PAIR_WHOLE = %w[select filter find_all reject find detect min_by max_by sort_by group_by partition each_entry drop_while].freeze

  # このファイルに、Method の値を作る呼び出しがありうるか
  def method_values?
    if @method_values.nil?
      queue = [@pass_root]
      @method_values = false
      while (n = queue.shift)
        @method_values ||= n.is_a?(Prism::CallNode) && n.name.match?(/method\z|\A(?:__send__|send|public_send)\z/) && n.name != :define_method
        queue.concat(n.compact_child_nodes)
      end
    end
    @method_values
  end

  # `|x,|` は引数の数が1つでも、配列を分解する
  def trailing_comma?
    if @trailing_comma.nil?
      queue = [@pass_root]
      @trailing_comma = false
      while (n = queue.shift)
        @trailing_comma ||= n.is_a?(Prism::ImplicitRestNode)
        queue.concat(n.compact_child_nodes)
      end
    end
    @trailing_comma
  end

  # このファイルの each が、どれもブロックに値を1つだけ渡すか、渡さないか
  def one_value_each?
    @one_value_each = (user_defs("each")&.values || [nil]).all? { |d| d && (d.parameters&.block ? one_value_block?(d) : [1, :unused].include?(yield_size(d))) } if @one_value_each.nil?
    @one_value_each
  end

  # ほかの読み方がない `v.f(&k)`。k が nil なら、組み込みの値にはブロックなしの呼び出し。
  # `C.new(…).f(&k)` は組み込みの値ではないので、ast.rb はここを呼ばない（文ごとの仕様に分けられる形のままにする）
  def nil_pass(name, recv, args, pe)
    @pass_id += 1
    var = ->(x) { { t: "var", name: "%bp#{@pass_id}#{x}" } }
    r, k = var["r"], var["k"]
    xs = args.each_index.map { var["a#{_1}"] }
    built_in = %w[Array Hash Range Numeric String Symbol].map { { t: "is_a", recv: r, class: _1 } }.reduce { |a, b| { t: "or", lhs: a, rhs: b } }
    body = { t: "if", cond: { t: "and", lhs: { t: "is_a", recv: k, class: "NilClass" }, rhs: built_in }, then: { t: "send", recv: r, name:, args: xs },
             else: pass_builtin(name, r, k, xs, { t: "send_proc", recv: r, name:, args: xs, block: k }) }
    [[r, recv], *xs.zip(args), [k, pass_value(k, pe)]].reverse.reduce(body) { |acc, (v, e)| { t: "seq", first: { t: "assign", name: v[:name], value: e }, second: acc } }
  end

  # 開いた Integer・Float・String に足したメソッドを、ブロックつきで呼ぶ形。評価器は、数と、書き換えのない String の受け手のブロックつきの呼び出しを組み込みのメソッドとしか
  # 見ないので、受け手がそのクラスの値なら、クラスのメソッドを直接呼ぶ（`owned_call` と同じ形）。`out` は読み終わったもとの呼び出し
  def opened_block_call(node, out)
    name = node.name.to_s
    opened = OPEN_CLASSES.keys.select { |c| opened_names(c).include?(name) }
    return out if opened.empty? || out[:t] != "send_block"

    @pass_id = (@pass_id || 0) + 1
    var = ->(x) { { t: "var", name: "%bp#{@pass_id}#{x}" } }
    r = var["r"]
    xs = out[:args].each_index.map { var["a#{_1}"] }
    body = opened.reduce(out.merge(recv: r, args: xs)) do |rest, c|
      direct = out.slice(:params, :locals, :body).merge(t: "call_block", name: "#{c}##{name}", args: [r, *xs])
      { t: "if", cond: { t: "is_a", recv: r, class: c }, then: direct, else: rest }
    end
    [[r, out[:recv]], *xs.zip(out[:args])].reverse.reduce(body) do |acc, (v, e)|
      { t: "seq", first: { t: "assign", name: v[:name], value: e }, second: acc }
    end
  end

  # Object のメソッドで、受け手をブロックに渡すもの
  PASS_SELF = %w[tap then yield_self].freeze

  # `&k` の値。Method は、CRuby と同じく to_proc で Proc にしてから渡す
  def pass_value(k, pe)
    return pe unless method_values? && !%w[proc nil sym].include?(pe[:t])

    { t: "seq", first: { t: "assign", name: k[:name], value: pe },
      second: { t: "if", cond: { t: "is_a", recv: k, class: "Method" }, then: { t: "send", recv: k, name: "to_proc", args: [] }, else: k } }
  end

  # 組み込みの値のうち、メソッド name がブロックを使わないものと、name を持たないもの（NoMethodError になる）には、k を渡さずに呼ぶ
  def pass_builtin(name, r, k, xs, rest)
    return rest if OPEN_CLASSES.keys.any? { |c| @class_nodes[c] }

    plain = { t: "send", recv: r, name:, args: xs }
    callable = %w[NilClass Proc Symbol Hash].map { { t: "is_a", recv: k, class: _1 } }
    ks = CoreMethods::VALUE_CLASSES
    without = PASS_VALUES.reject { |c| ks.fetch(c).include?(name) || CoreMethods::OBJECT.include?(name) }
    without = PASS_IGNORED.include?(name) ? PASS_VALUES : rescues? ? without : []
    return rest if without.empty?

    any = ->(xs) { xs.reduce { |a, b| { t: "or", lhs: a, rhs: b } } }
    { t: "if", cond: { t: "and", lhs: any[callable], rhs: any[without.map { { t: "is_a", recv: r, class: _1 } }] }, then: plain, else: rest }
  end

  # 組み込みの値のクラス（意味論が、CRuby にないメソッドの NoMethodError を起こすもの）
  PASS_VALUES = CoreMethods::VALUE_CLASSES.keys.freeze
  # どのクラスでもブロックを使わないもの。ast.rb が別の形に読む名前は除く
  PASS_IGNORED = (SourceRewrite::UnusedBlockPass::NAMES.map(&:to_s) + %w[eql?] - %w[is_a? kind_of? instance_of? nil? equal? frozen? hash inspect to_s]).freeze

  # NoMethodError を受け取りうるファイルか
  def rescues?
    if @rescues.nil?
      queue = [@pass_root]
      @rescues = false
      while (n = queue.shift)
        @rescues ||= n.is_a?(Prism::RescueNode) || n.is_a?(Prism::RescueModifierNode)
        queue.concat(n.compact_child_nodes)
      end
    end
    @rescues
  end

  # 受け手のクラスごとに、渡す値の数が違うか、ブロックを使わない組み込みのメソッド
  def pass_by_class(name, recv, args, pe)
    own = PASS_SELF.include?(name) && @class_methods.include?(name) ? user_defs(name) : {}
    return nil if own.nil?

    return nil if OPEN_CLASSES.keys.any? { |c| opened_names(c).include?(name) }

    @pass_id = (@pass_id || 0) + 1
    var = ->(x) { { t: "var", name: "%bp#{@pass_id}#{x}" } }
    r, k = var["r"], var["k"]
    xs = args.each_index.map { var["a#{_1}"] }
    rest = pass_builtin(name, r, k, xs, { t: "send_proc", recv: r, name:, args: xs, block: k })
    is_a = ->(e, c) { { t: "is_a", recv: e, class: c } }
    body =
      if PASS_SELF.include?(name)
        return nil if args.any?

        done = ->(v) { name == "tap" ? { t: "seq", first: v, second: r } : v }
        out = { t: "if", cond: is_a[k, "Proc"], then: done[{ t: "send", recv: k, name: "call", args: [r] }], else: rest }
        if (sym = symbol_calls(k, false))
          out = { t: "if", cond: is_a[k, "Symbol"], then: done[sym[r]], else: out }
        end
        own.keys.reduce(out) { |acc, c| { t: "if", cond: is_a[r, c], then: rest, else: acc } }
      else
        plain = ->(extra) { { t: "send#{extra}", recv: r, name:, args: xs } }
        ns = PASS_BY_CLASS[name]&.then { |sizes, by| sizes.cover?(args.size) ? by : {} } || {}
        # fetch の既定値は、ブロックがあれば使わない
        one = name == "fetch" && xs.size == 2 ? ->(extra) { plain[extra].merge(args: extra.empty? ? xs : xs[0, 1]) } : plain
        # Hash の min・max・minmax は、組の配列にしたのと同じ
        pairs = ->(extra) { plain[extra].merge(recv: { t: "send", recv: r, name: "to_a", args: [] }) }
        arms = PASS_LATER.include?(name) ? [["Array", later(name, r, k, rest)]] : ns.map { |c, n| [c, yielded(k, n, one, rest, spread: c == "Array" ? PASS_SPREAD[name]&.call(args.size) : nil)] }
        arms << ["Hash", yielded(k, 2, pairs, rest)] if %w[min max minmax].include?(name)
        # Hash の fetch と delete は、キーがないときだけブロックにキーを渡す
        if (name == "delete" && xs.size == 1) || name == "fetch"
          missing = { t: "and", lhs: is_a[k, "Proc"], rhs: { t: "not", arg: { t: "send", recv: r, name: "key?", args: xs[0, 1] } } }
          known = { t: "or", lhs: is_a[k, "Proc"], rhs: is_a[k, "NilClass"] }
          absent = { t: "send", recv: k, name: "call", args: xs[0, 1] }
          # 凍っていれば、キーがなくても delete が FrozenError にする
          absent = { t: "seq", first: plain[""], second: absent } if name == "delete"
          arms << ["Hash", { t: "if", cond: missing, then: absent, else: { t: "if", cond: known, then: plain[""], else: rest } }]
        end
        callable = %w[NilClass Proc Symbol Hash].map { is_a[k, _1] }.reduce { |a, b| { t: "or", lhs: a, rhs: b } }
        PASS_UNUSED.each { |c, ms| arms << [c, { t: "if", cond: callable, then: plain[""], else: rest }] if ms.include?(name) }
        arms.reverse.reduce(rest) { |acc, (c, e)| { t: "if", cond: is_a[r, c], then: e, else: acc } }
      end
    [[r, recv], *xs.zip(args), [k, pass_value(k, pe)]].reverse.reduce(body) { |acc, (v, e)| { t: "seq", first: { t: "assign", name: v[:name], value: e }, second: acc } }
  end

  # ブロックを Proc にして覚える Enumerator を返すもの（ast.rb の chunk_enum_call と同じ内部のメソッドに渡す）
  PASS_LATER = %w[chunk chunk_while slice_when].freeze

  def later(name, r, k, rest)
    make = ->(f) { { t: "send", recv: r, name: "%#{name}_e", args: [f] } }
    out = { t: "if", cond: { t: "is_a", recv: k, class: "Proc" }, then: make[k], else: rest }
    procs = name == "chunk" && symbol_procs(k)
    procs ? { t: "if", cond: { t: "is_a", recv: k, class: "Symbol" }, then: make[procs], else: out } : out
  end

  # `&f` の f が Proc でないとき。nil ならブロックなしの呼び出し、Symbol なら `{ |x| x.sym }`、Hash なら `{ |x| h[x] }`（1つの値を渡すもの）。
  # 意味論には、名前が値で決まる呼び出しがない。ファイルに書いてある Symbol と文字列から名前の候補を作り、実行時の値と比べて呼び分ける。
  # どの候補でもなければ意味論の対象外で止まる
  def pass_other(name, r, k, xs, plain, call, rest)
    built_in = { t: "or", lhs: plain, rhs: { t: "is_a", recv: r, class: "Hash" } }
    bare = { t: "send", recv: r, name:, args: xs }
    out = { t: "if", cond: { t: "and", lhs: { t: "is_a", recv: k, class: "NilClass" }, rhs: built_in }, then: bare, else: rest }
    two = SYM_BLOCK_TWO.include?(name) || %w[each_with_index each_with_object].include?(name)
    return out if PASS_TWO.include?(name) && !two

    unless two
      out = { t: "if", cond: { t: "and", lhs: { t: "is_a", recv: k, class: "Hash" }, rhs: plain }, then: call[1] { |x| { t: "send", recv: k, name: "[]", args: [x] } }, else: out }
    end
    body = symbol_calls(k, two) or return out
    # Hash の値は [キー, 値] の組。キーと値を分けて渡すメソッド（select など）は、`key.sym(value)` になるので読まない
    ok = two || PASS_PAIR.include?(name) || !made_symbols? ? plain : built_in
    # Hash でも、組をそのまま渡すと決まっているもの
    ok = built_in if %w[inject reduce sort each_with_object].include?(name)
    { t: "if", cond: { t: "and", lhs: { t: "is_a", recv: k, class: "Symbol" }, rhs: ok }, then: call[two ? 2 : 1] { |*ps| body[*ps] }, else: out }
  end

  # Symbol を、文面のリテラルのほかにも作りうるか
  def made_symbols?
    pass_symbols
    @pass_made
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
      arms.reverse.reduce(public_only? ? { t: "send", recv: x, name: "__send__", args: [public_mark, k, y].compact } : NO_SYMBOL) do |acc, (sym, e)|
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

  # def が yield でブロックに渡す値の数。場所で変わるか `*xs` なら :any、使わなければ :unused、決まらなければ nil
  def yield_size(d)
    return nil if d.parameters&.block || (d.body && contains_super?(d.body))

    sizes = []
    queue = [d.body].compact
    while (n = queue.shift)
      next if n.is_a?(Prism::DefNode)

      if n.is_a?(Prism::YieldNode)
        as = n.arguments&.arguments || []
        return nil if as.any? { |a| a.is_a?(Prism::KeywordHashNode) }

        sizes << (as.any? { |a| a.is_a?(Prism::SplatNode) } ? :any : as.size)
      end
      queue.concat(n.compact_child_nodes)
    end
    sizes.uniq.size > 1 ? :any : sizes[0] || :unused
  end

  # `v.f(args, &k)`・`f(args, &k)` の f が、yield でブロックを呼ぶこのファイルのメソッドのとき。値の数 n が決まっているものだけ、
  # `v.f(args) { |x| k.call(x) }` に読む。recv がなければトップレベルのメソッド
  def yield_pass(name, recv, args, pe, node, fn: nil)
    return nil if node.safe_navigation?

    arms = if recv
             users = user_defs(name) or return nil
             users.map { |c, d| [c, d.parameters&.block ? nil : yield_size(d), d] } + mixin_arms(name, args.size, users)
           elsif fn
             d = function_def(fn) or return nil
             [[nil, d.parameters&.block ? nil : yield_size(d), d]]
           else
             ds = @top_stmts.grep(Prism::DefNode).select { |d| d.receiver.nil? && d.name.to_s == name }
             [[nil, ds.size == 1 ? yield_size(ds[0]) : nil, ds[0]]]
           end
    ds = arms.map { _1[2] }.compact.select { |d| d.parameters&.block }
    return nil if arms.none? { |_, n, _| n } && !(!proc_value?(node.block.expression) && callable_values? && ds.any? && ds.all? { |d| one_value_block?(d) })

    @pass_id = (@pass_id || 0) + 1
    var = ->(x) { { t: "var", name: "%bp#{@pass_id}#{x}" } }
    r, k = var["r"], var["k"]
    xs = args.each_index.map { var["a#{_1}"] }
    vars = [*([r, recv] if recv)].each_slice(2).to_a + xs.zip(args) + [[k, pass_value(k, pe)]]
    plain = ->(extra) { recv ? { t: "send#{extra}", recv: r, name:, args: xs } : { t: "call#{extra}", name:, args: xs } }
    rest = plain["_proc"].merge(block: blk_value(k, ds))
    others = recv ? (block_pass(node, name, r, xs, k, own: false) || pass_builtin(name, r, k, xs, rest)) : rest
    body = arms.reverse.reduce(others) do |acc, (c, n, _)|
      e = n ? yielded(k, n, plain, rest) : rest
      c ? { t: "if", cond: { t: "is_a", recv: r, class: c }, then: e, else: acc } : e
    end
    vars.reverse.reduce(body) { |acc, (v, e)| { t: "seq", first: { t: "assign", name: v[:name], value: e }, second: acc } }
  end

  # Enumerable を取り込んだこのファイルのクラスのうち、name を自分では定義しないもの。each はいつも値を1つ渡し、name はブロックに
  # 決まった数の値を渡す
  MIXIN_SIZES = { "find_all" => 1, "inject" => 2, "reduce" => 2, "each_with_index" => 2, "each_with_object" => 2, "zip" => 1, "each_slice" => 1, "each_cons" => 1 }.freeze

  def mixin_arms(name, argc, users)
    n = MIXIN_SIZES[name]
    return [] if n.nil? || !@class_methods.include?(name) || argc != { "each_with_object" => 1, "each_slice" => 1, "each_cons" => 1, "zip" => 1 }.fetch(name, 0) && !(argc == 1 && %w[inject reduce].include?(name))
    return [] unless plain_each?

    @class_nodes.keys.select { |c| !users.key?(c) && body_includes(class_body(@class_nodes[c])).include?("Enumerable") }.map { |c| [c, n, nil] }
  end

  # このファイルの each が、どれも値を1つ渡すか（`yield [a, b]` は、ブロックの引数に分けられる）
  def plain_each?
    return @plain_each unless @plain_each.nil?

    eachs = find_nodes(@program_root, Prism::DefNode) { _1.is_a?(Prism::DefNode) && _1.name == :each }
    @plain_each = eachs.any? && eachs.none? { _1.parameters&.block } && eachs.flat_map { |d| find_nodes(d, Prism::YieldNode) { _1.is_a?(Prism::YieldNode) } }.all? do |y|
      as = y.arguments&.arguments.to_a
      as.size == 1 && ![Prism::ArrayNode, Prism::SplatNode, Prism::KeywordHashNode].any? { |c| as[0].is_a?(c) }
    end
  end

  # `M.f` の、このファイルの def。上のクラスのものも見る。1つに決まらなければ nil
  def function_def(fn)
    m, name = fn.split(".", 2)
    seen = []
    while m && !seen.include?(m)
      seen << m
      body = (@class_nodes[m] || @module_defs[m])&.body
      ds = body.is_a?(Prism::StatementsNode) ? body.body.select { |d| d.is_a?(Prism::DefNode) && d.name.to_s == name && d.receiver.is_a?(Prism::SelfNode) } : []
      return ds[0] if ds.size == 1
      return nil if ds.any?

      m = @class_parents[m]
    end
  end

  # `&k` で `&blk` を受け取る定義 ds に渡す式。Symbol の k は `->(x) { x.sym }`、Hash の k は `k.to_proc` にする。
  # `:sym.to_proc` は呼び方で引数の数が変わるので、どの定義も blk をいつも値1つで呼ぶときだけ。ほかは k のまま
  def blk_value(k, ds)
    return k unless ds.any? && callable_values?
    return public_only? ? { t: "if", cond: { t: "is_a", recv: k, class: "Symbol" }, then: symbol_proc(k), else: k } : k unless ds.all? { |d| one_value_block?(d) }

    out = { t: "if", cond: { t: "is_a", recv: k, class: "Hash" }, then: { t: "send", recv: k, name: "to_proc", args: [] }, else: k }
    procs = symbol_procs(k) or return out
    { t: "if", cond: { t: "is_a", recv: k, class: "Symbol" }, then: procs, else: out }
  end

  # `&e` の e が、いつも Proc か（代入の前に読めば nil）。proc・lambda のリテラルと、ファイル全体で同じ名前にそれしか代入しない
  # ローカル変数。引数や多重代入の名前と重なるものは、値がわからないので false
  def proc_value?(e)
    e = e.body.body[0] while e.is_a?(Prism::ParenthesesNode) && e.body.is_a?(Prism::StatementsNode) && e.body.body.size == 1
    return proc_literal?(e) unless e.is_a?(Prism::LocalVariableReadNode)

    pass_symbols
    writes = @pass_writes[e.name]
    writes&.any? && writes.all? { |w| w.is_a?(Prism::LocalVariableWriteNode) && proc_literal?(w.value) }
  end

  def proc_literal?(e)
    return true if e.is_a?(Prism::LambdaNode)

    pass_symbols
    e.is_a?(Prism::CallNode) && e.receiver.nil? && PROC_KERNEL.include?(e.name.to_s) && e.block.is_a?(Prism::BlockNode) && !@pass_own_proc
  end

  # Proc でない値を `&` で渡しうるか。Symbol も Hash も文面になければ、読み替えない
  def callable_values?
    pass_symbols
    @pass_callable
  end

  # 意味論の `Symbol#to_proc`（名前は動かすときに決まってよい。docs/decisions/2026-12-27-runtime-calls.md）
  def symbol_proc(k) = { t: "send", recv: k, name: "to_proc", args: [] }

  # 名前で断られるメソッド（private・トップレベルの def を除く）のないファイルか
  def public_only? = !@growth_source.b.match?(PRIVACY)

  # トップレベルの def と `initialize` は、書かなくても private。名前になりうるファイルでは、`__send__` に重ねる `:public_send`
  def public_mark = ({ t: "sym", v: "public_send" } if @top_methods.any? || @growth_source.b.match?(/[:"']initialize\b/n))

  PRIVACY = /\b(?:private|protected|module_function|private_class_method)\b|[:"'](?:initialize_(?:copy|dup|clone)\b|respond_to_missing\?)/n

  def symbol_procs(k)
    arms = symbol_arms(false)
    return nil if arms.empty? && !public_only?

    arms.reverse.reduce(public_only? ? symbol_proc(k) : NO_SYMBOL) do |acc, (sym, e)|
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
        # `each_with_index` などの Enumerator は、値を2つ渡す
        @one_value_pass = n.receiver && !(n.receiver.is_a?(Prism::CallNode) && %i[each_with_index with_index each_with_object with_object].include?(n.receiver.name)) && PASS_ONE.include?(n.name.to_s) && !@class_methods.include?(n.name.to_s)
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
    if n == :any
      call = lambda do |size|
        xs = (0...size).map { |i| { t: "var", name: "#{k[:name]}x#{i}" } }
        plain["_block"].merge(params: xs.map { _1[:name] }, locals: xs.map { _1[:name] }, body: { t: "send", recv: k, name: "call", args: xs })
      end
      proc = { t: "if", cond: { t: "is_a", recv: k, class: "Proc" }, then: by_arity(k, call, rest), else: rest }
      return { t: "if", cond: { t: "is_a", recv: k, class: "NilClass" }, then: plain[""], else: proc }
    end

    unused = n == :unused
    n = 0 if unused
    xs = (0...n).map { |i| { t: "var", name: "#{k[:name]}x#{i}" } }
    names = xs.map { _1[:name] }
    blk = ->(body, more = []) { block_twin(plain["_block"].merge(params: names, locals: names + more, body:)) }
    out = rest
    out = { t: "if", cond: { t: "is_a", recv: k, class: "Hash" }, then: blk[{ t: "send", recv: k, name: "[]", args: xs }], else: out } if n == 1
    # ブロックを使わない def には、中身のないブロックで足りる（`yield` だけの def は、Symbol の Proc に受け手がなくて ArgumentError になる）
    out = { t: "if", cond: { t: "is_a", recv: k, class: "Symbol" }, then: blk[{ t: "nil" }], else: out } if unused
    if [1, 2].include?(n) && (body = symbol_calls(k, n == 2))
      out = { t: "if", cond: { t: "is_a", recv: k, class: "Symbol" }, then: blk[body[*xs], %w[__bp_x __bp_y]], else: out }
    end
    out = { t: "if", cond: { t: "is_a", recv: k, class: "Proc" }, then: blk[spread ? spread_call(k, xs[0], spread) : { t: "send", recv: k, name: "call", args: xs }], else: out }
    { t: "if", cond: { t: "is_a", recv: k, class: "NilClass" }, then: plain[""], else: out }
  end

  # dual_block の、組み込みの値での読み方がふつうの `send_block` でないメソッド。[受け手のクラス（nil なら何でも）, 式] を返す手続き
  def special_block(node)
    name = node.name.to_s
    return nil if OPEN_CLASSES.keys.any? { |c| @class_nodes[c] }

    if PASS_SELF.include?(name)
      return nil if node.arguments || breaks?(node.block)

      lambda do |r, _, raw, _|
        run = raw.merge(recv: { t: "array", elems: [r] }, name: name == "tap" ? "each" : "map")
        [nil, name == "tap" ? { t: "seq", first: run, second: r } : { t: "send", recv: run, name: "[]", args: [{ t: "int", v: "0" }] }]
      end
    elsif PASS_LATER.include?(name) && node.arguments.nil?
      ->(r, _, _, passed) { passed[:block] && [%w[Array], { t: "send", recv: r, name: "%#{name}_e", args: [passed[:block]] }] }
    elsif PASS_IGNORED.include?(name)
      ->(r, xs, _, _) { [PASS_VALUES, { t: "send", recv: r, name:, args: xs }] }
    end
  end

  # ブロックの中に、そのブロックを抜ける break がありうるか
  def breaks?(block)
    queue = [block.body].compact
    while (n = queue.shift)
      return true if n.is_a?(Prism::BreakNode)

      queue.concat(n.compact_child_nodes)
    end
    false
  end

  # `v.f(args) { … }` で、このファイルのどこかの f が `&blk` を受け取るとき。意味論の組み込みのメソッドと、yield でブロックを呼ぶ
  # メソッドにはブロックのまま、`&blk` を受け取るメソッドには Proc にして渡す。受け手のクラスは実行時に見る。読み替えないなら nil
  def dual_block(node)
    name = node.name.to_s
    return nil if node.receiver.nil? || node.receiver.is_a?(Prism::SelfNode) || !node.block.is_a?(Prism::BlockNode) || class_receiver?(node.receiver) || self_function(node)
    return nil if node.safe_navigation?
    return nil unless @class_methods.include?(name) && (@dual_depth || 0) < DUAL_DEPTH

    special = special_block(node)
    return nil unless @blk_methods.include?(name) || special

    return nil if chunk_enum?(node) && !special || lazy_block_op?(node) || keyword_args?(node) || step_kw?(node)
    return nil if BINOPS.include?(name) || %w[puts p].include?(name)

    users = user_defs(name) or return nil
    built_in = (BUILTIN_ENUM_SENDS.include?(name) || BLOCK_SENDS.include?(name)) &&
               (node.arguments.nil? || BUILTIN_ENUM_SENDS.include?(name) || BLOCK_SENDS_WITH_ARGS.include?(name)) &&
               OPEN_CLASSES.keys.none? { |c| opened_names(c).include?(name) }
    built_in = false if special
    return nil unless special || built_in || users.values.any? { |d| d.parameters&.block.nil? }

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
    if special
      cs, own = special[r, xs, raw, passed] || [nil, passed]
      classes = cs&.map { { t: "is_a", recv: r, class: _1 } }&.reduce { |a, c| { t: "or", lhs: a, rhs: c } }
      other = classes ? { t: "if", cond: classes, then: own, else: passed } : own
      body = users.to_a.reverse.reduce(other) { |acc, (k, d)| { t: "if", cond: { t: "is_a", recv: r, class: k }, then: d.parameters&.block.nil? ? opened_block_call(node, raw) : passed, else: acc } }
      return [[r, recv], *xs.zip(args)].reverse.reduce(body) { |acc, (v, e)| { t: "seq", first: { t: "assign", name: v[:name], value: e }, second: acc } }
    end
    last = built_in ? BUILTIN_RECEIVERS.map { { t: "is_a", recv: r, class: _1 } }.reduce { |a, c| { t: "or", lhs: a, rhs: c } } : { t: "false" }
    cond = users.to_a.reverse.reduce(last) do |acc, (k, d)|
      { t: "if", cond: { t: "is_a", recv: r, class: k }, then: { t: d.parameters&.block.nil? ? "true" : "false" }, else: acc }
    end
    body = { t: "if", cond:, then: opened_block_call(node, raw), else: passed }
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
      nodes = []
      @pass_callable = @pass_made = @pass_own_proc = false
      @pass_writes = Hash.new { |h, k| h[k] = [] }
      while (n = queue.shift)
        nodes << n
        @pass_callable ||= [Prism::SymbolNode, Prism::InterpolatedSymbolNode, Prism::HashNode, Prism::KeywordHashNode].any? { n.is_a?(_1) } || (n.is_a?(Prism::CallNode) && %i[to_sym intern to_h].include?(n.name))
        # ローカル変数に値を入れるノード（代入・多重代入・引数・`for` など）。どれも名前が name にある
        @pass_writes[n.name] << n if n.class.name.match?(/::(?:LocalVariable\w*(?:Write|Target)|\w*Parameter|BlockLocalVariable)Node\z/) && n.respond_to?(:name)
        @pass_own_proc ||= n.is_a?(Prism::DefNode) && PROC_KERNEL.include?(n.name.to_s)
        names << n.unescaped if (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && n.unescaped.valid_encoding? && n.unescaped.match?(/\A[a-z_]\w*[?!]?\z/)
        queue.concat(n.compact_child_nodes)
      end
      @pass_made = nodes.any? { |x| x.is_a?(Prism::CallNode) && %i[to_sym intern].include?(x.name) || x.is_a?(Prism::InterpolatedSymbolNode) }
      names |= SourceRewrite::MadeNames.of(nodes, CoreMethods::VALUE_CLASSES.values.flatten.uniq | @class_methods.to_a.map(&:to_s))
      names.size > 24 ? [] : names
    end
  end
end
