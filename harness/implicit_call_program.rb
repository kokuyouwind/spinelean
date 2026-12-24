# frozen_string_literal: true

# core_class_check.rb の `--kind implicit` が使う、組み込みが中で呼びうる名前（to_s・each・size・to_proc など）を定義し直す
# ランダムなプログラム（docs/decisions/2026-12-24-implicit-callers.md）。
#
# 定義し直したメソッドは、呼ばれるたびに番号を $log に足す。実測の表（harness/implicit_callers.rb）に抜けがあると、
# 組み込みから呼ばれた分が、書き換えた後の $log に出てこない。
class ImplicitCallProgram
  # 名前 => [引数, 本体の候補]。本体は、その名前の約束する型の値を返す
  METHODS = {
    "to_s" => ["", ['"T"', '"T" + size.to_s', '"<" + self.class.name + ">"']],
    "to_proc" => ["", ["proc { |x| [x, 1] }", "lambda { |x| x }", "(k = self; proc { |x| [k, x] })"]],
    "each" => ["(&b)", ["b.call(1); self"]],
    "to_a" => ["", ["[7, 8]"]], "to_i" => ["", ["7"]], "to_f" => ["", ["7.5"]], "to_sym" => ["", [":zz"]], "to_h" => ["", ["{ z: 1 }"]],
    "size" => ["", ["3"]], "length" => ["", ["3"]], "count" => ["", ["3"]], "first" => ["", ["9"]], "last" => ["", ["9"]], "min" => ["", ["9"]], "max" => ["", ["9"]],
    "empty?" => ["", ["true", "false"]], "any?" => ["", ["true", "false"]], "include?" => ["(x)", ["true", "false"]], "key?" => ["(x)", ["true", "false"]],
    "succ" => ["", ["5"]], "abs" => ["", ["5"]], "zero?" => ["", ["true"]], "negative?" => ["", ["true"]], "integer?" => ["", ["false"]],
    "fetch" => ["(x)", ["x"]], "dig" => ["(x)", ["x"]], "+" => ["(x)", ["x"]], "-" => ["(x)", ["x"]], "*" => ["(x)", ["x"]], "/" => ["(x)", ["x"]], "%" => ["(x)", ["x"]],
    "<" => ["(x)", ["true"]], ">" => ["(x)", ["true"]], "<=" => ["(x)", ["true"]], "&" => ["(x)", ["x"]], "<<" => ["(x)", ["self"]], "[]" => ["(x)", ["x"]],
    "floor" => ["", ["5"]], "round" => ["", ["5"]], "ceil" => ["", ["5"]], "even?" => ["", ["true"]], "nil?" => ["", ["false"]], "itself" => ["", ["4"]],
    "reverse" => ["", ["self"]], "dup" => ["", ["self"]], "freeze" => ["", ["self"]], "frozen?" => ["", ["true"]], "join" => ["", ['"J"']], "map" => ["(&b)", ["[b.call(1)]"]],
    "call" => ["(x)", ["x"]], "inspect" => ["", ['"I"']], "hash" => ["", ["1"]], "upcase" => ["", ["self"]], "keys" => ["", ["[1]"]], "values" => ["", ["[1]"]]
  }.freeze
  CLASSES = %w[Integer Integer String Array Hash Symbol NilClass Float Range TrueClass Proc Object].freeze
  VALUES = ["3", "0", "-2", "10", '"ab"', '""', "[3, 1, 2]", "[]", "[[1, 2], [3, nil]]", "{ a: 1, b: 2 }", "{}", ":sym", "nil", "2.5", "(1..3)", "true", "->(x) { x }"].freeze
  # `V` と `W` に値、`N` に定義し直した名前が入る
  CALLS = [
    "V.N", "V.N", "V.N", "V.N(W)", "V.N(W)", "V.N { |x| x }", "V&.N", "[V, W].map(&:N)", "V OP W", "V OP W",
    '"a#{V}b"', '"#{V}#{W}"', '"#{V.N}"', '"#{"lit"}#{V}"', "[V, [W, nil]].join('-')", "[V, W].join", "String(V)", "%w[a b].join(\"/\")",
    "[1, 2].map(&V)", "[3].each(&V)", "[V, W].size", "[V, W].first", "[V, W].include?(W)", "[V, W].compact", "[V].flatten", "[V, W].uniq.size",
    "[3, 1, 2].sort", "[3, 1, 2].min", "[3, 1].max", "[1, 2, 3].sum", "[1, 2].reduce(:+)", "[1, 2].inject { |a, b| a + b }", "[1, 2].each_slice(1).to_a", "[1, 2, 3].select(&:even?)",
    "[2, 1].sort_by { |x| x }", "[1, 2].each_with_index.map { |x, i| x }", "[1, 2, 3].partition { |x| x > 1 }", "[1, 2].zip([3, 4])", "[1, 2].reverse", "[1, 2].dig(0)", "[1, 2].fetch(0)",
    "{ a: 1 }.map { |k, v| v }", "{ a: 1 }.fetch(:a)", "{ a: 1 }.to_a", "{ a: { b: 1 } }.dig(:a, :b)", "{ a: 1 }.merge({ b: 2 })", "{ a: 1 }.any?", "{ a: 1 }.key?(:a)",
    '"abc".sub("b", "x")', '"abc".center(7)', '"a,b".split(",")', '"abc".upcase', '"abc".chars', '"abc" * 2', '"12".to_i', '"abc".reverse', '"abc".size',
    "(1..3).to_a", "(1..3).sum", "(1..3).include?(2)", "(1...4).size", "1.step(5, 2).to_a", "(1..5).step(2).to_a", "((1..5) % 2).to_a", "(1..5).step(2).include?(3)", "1.step(5, 2) { |x| x }", "3.downto(1).to_a", "1.upto(3).to_a", "3.times.to_a", "5.clamp(1, 3)", "7.divmod(2)", "2**5", "-3.abs", "10.digits", "3.pred", "3.round", "2.7.floor",
    "(case V when Integer then 1 when 1..3 then 2 else 3 end)", "(x, y = V; [x, y])", "[*V]", "(V == W)", "(V != W)", "V.class", "V.nil?", "V.is_a?(Integer)", "(V in [a, b])", "[V, W].count(W)",
    'format("%d", 3)', 'format("%s", V)', "V.frozen?", "V.dup", "V.hash == V.hash", "Integer(\"3\")", "Array(V)"
  ].freeze

  def initialize(rng)
    @rng = rng
    @n = 0
  end

  def source
    @names = Array.new(1 + @rng.rand(3)) { pick(@rng.rand < 0.3 ? %w[to_s to_proc] : METHODS.keys) }.uniq
    defs = @names.flat_map { |name| Array.new(1 + @rng.rand(2)) { definition(name) } }
    calls = Array.new(2 + @rng.rand(4)) { statement }
    "#{["$log = []", *defs, *calls, "p $log"].join("\n")}\n"
  end

  private

  def pick(list) = list[@rng.rand(list.size)]

  def definition(name)
    params, bodies = METHODS.fetch(name)
    @n += 1
    "class #{pick(CLASSES)}\n  def #{name}#{params}\n    $log = [$log, #{@n}]\n    #{pick(bodies)}\n  end\nend"
  end

  def statement
    call = pick(CALLS)
    word, op = @names.partition { _1.match?(/\A\w/) }
    return statement if call.match?(/\bN\b/) && word.empty? || call.include?("OP") && (op -= ["[]"]).empty?

    text = call.gsub(/\b[VW]\b/) { "(#{pick(VALUES)})" }.gsub(/\bN\b/) { pick(word) }.gsub("OP") { pick(op) }
    body = @rng.rand < 0.15 ? "#{pick(%w[puts print])}(#{text})" : "p(#{text})"
    "begin; #{body}; rescue StandardError; puts \"error\"; end"
  end
end
