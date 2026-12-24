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
  # 値を1つ渡すものと、2つ渡すもの（受け取った `&b` を渡す BlockPass と同じ表に、ブロックつきでしか読まないものを足す）
  PASS_ONE = (SourceRewrite::BlockPass::ONE + %i[each_pair each_slice each_cons]).map(&:to_s).freeze
  PASS_TWO = (SourceRewrite::BlockPass::TWO + %i[each_with_object]).map(&:to_s).freeze
  # 値を1つ渡すもので、Hash だけは2つ渡すもの
  PASS_PAIR = %w[select filter reject select! filter! reject! delete_if keep_if].freeze
  # Hash でも、値を1つだけ渡すと決まっているもの
  PASS_ITEM = %w[each_key each_value transform_values transform_keys].freeze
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
    return nil unless (PASS_ONE + PASS_TWO + PASS_PAIR).include?(name) && (BLOCK_SENDS.include?(name) || BUILTIN_ENUM_SENDS.include?(name))
    return nil unless args.empty? || BUILTIN_ENUM_SENDS.include?(name) || BLOCK_SENDS_WITH_ARGS.include?(name)
    return nil if OPEN_CLASSES.keys.any? { |c| @class_nodes[c] && class_member_names(@class_nodes[c]).include?(name) }

    @pass_id += 1
    var = ->(x) { { t: "var", name: "%bp#{@pass_id}#{x}" } }
    r, k = var["r"], var["k"]
    xs = args.each_index.map { var["a#{_1}"] }
    is_a = ->(e, c) { { t: "is_a", recv: e, class: c } }
    call = lambda do |n|
      ps = (0...n).map { var["x#{_1}"] }
      names = ps.map { _1[:name] }
      { t: "send_block", recv: r, name:, args: xs, params: names, locals: names, body: { t: "send", recv: k, name: "call", args: ps } }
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
    body = { t: "if", cond: { t: "not", arg: is_a[k, "Proc"] }, then: rest,
             else: { t: "if", cond: plain, then: call[n], else: { t: "if", cond: hash, then: call[PASS_PAIR.include?(name) ? 2 : n], else: rest } } }
    [source, [r, recv], *xs.zip(args), [k, pe]].compact.reverse.reduce(body) do |acc, (v, e)|
      { t: "seq", first: { t: "assign", name: v[:name], value: e }, second: acc }
    end
  end
end
