# frozen_string_literal: true

# まとめて読めるようにした小さな書き方のランダムな差分テスト（docs/decisions/2026-12-25-small-forms.md）。
#
#   $CRUBY harness/small_forms_check.rb [--seed N] [--count N]
#
# 変数に入れた Lazy の段の並び、`object_id` の比べ方、`instance_variables` の並び、String の `clamp`、`&.` の鎖、`redo`、
# ブロックなしの `loop`、`bytesplice`・`undump`・`Range.new` などを、1本に2つずつ入れる。

require_relative "random_compare"

seed = 1
count = 160
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/small_forms_check.rb [--seed N] [--count N]"
  end
end

class SmallFormsProgram
  PARTS = %i[lazy lazy object_ids ivars clamp safe_calls redo_blocks loops bytes calls errors].freeze

  def initialize(rng) = @rng = rng

  def source = Array.new(2) { pick(PARTS) }.uniq.map { send(_1) }.join("\n")

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def int = @rng.rand(6)
  def ints = "[#{Array.new(@rng.rand(6)) { int - 1 }.join(", ")}]"

  def lazy
    src = pick([ints, ints, "(1..#{int + 3})", "(1..)", "#{ints}.each_with_index", "#{ints}.each_slice(2)", "{ a: 1, b: 2 }"])
    pairs = src.include?("index") || src.include?("{")
    lists = src.include?("slice")
    steps = Array.new(1 + @rng.rand(3)) do
      form = pairs ? "|x, i|" : "|x|"
      e = pairs ? "i" : (lists ? "x.size" : "x")
      e = "x" if src.include?("{")
      next pick(["take(#{int})", "with_index", "uniq"]) if src.include?("{") || pairs && @rng.rand < 0.5

      pick(["select { #{form} log << #{e}; #{e} > #{int} }", "reject { #{form} #{e} == #{int} }", "take_while { #{form} #{e} < #{int + 2} }", "drop_while { #{form} #{e} < #{int} }",
            "take(#{int})", "drop(#{int})", "uniq", "compact", "each_slice(2)", "filter { #{form} #{e} != #{int} }", "zip([7, 8])", "zip(#{ints}, [nil])"])
    end
    # 形が変わる段の後は、値の中身を見ない
    steps = steps.take(steps.index { _1.match?(/slice|with_index|zip/) }&.succ || steps.size)
    names = steps.each_with_index.map { |s, i| "l#{i + 1} = l#{i}.#{s}\nlog << #{i}" }
    last = "l#{steps.size}"
    # 大きさを聞く。each_slice の後の大きさは、意味論の対象外で止まる
    names << "p #{Array.new(steps.size + 1) { |i| "l#{i}.size" }.join(", ")}" if @rng.rand < 0.4 && steps.none? { _1.include?("slice") }
    # 終わらない元は、限って取り出す
    ends = src == "(1..)" ? ["#{last}.first(#{int})"] : ["#{last}.to_a", "#{last}.first", "#{last}.first(#{int})", "#{last}.force.size", "#{last}.count", "#{last}.map { 1 }.sum", "#{last}.include?(#{int})", "#{last}.with_index.to_a", "#{last}.each { |x| log << 7 }", "#{last}.each_with_index.each { |x| log << 8 }"]
    ends = ["l0.first(#{int})", "l0.map { |x| x * 2 }.first(2)", "l0.select(&:even?).first(#{int})"] if src == "(1..)" && steps.any? { _1.match?(/take_while|select|reject|filter/) }
    "log = []\nl0 = #{src}.lazy\n#{names.join("\n")}\np #{pick(ends)}\np #{pick(ends)}, log\n"
  end

  def object_ids
    made = ["+\"s\"", "[1]", "nil", "3", "Object.new", ":a", "{}", "true"]
    vars = Array.new(3) { |i| "o#{i} = #{i.positive? && @rng.rand < 0.4 ? "o#{@rng.rand(i)}" : pick(made)}\n" }.join
    asks = Array.new(3) do
      a, b = Array.new(2) { "o#{@rng.rand(3)}" }
      pick(["#{a}.object_id == #{b}.object_id", "#{a}.object_id != #{b}.object_id", "#{a}.object_id.equal?(#{b}.object_id)", "#{a}.object_id.eql?(#{b}.object_id)", "ids[0].equal?(#{b}.object_id)", "ids[1].equal?(ids[2])", "#{a}.equal?(#{b})", "ids.include?(#{b}.object_id)", "ids.uniq.size", "ids.index(#{b}.object_id)", "ids.tally.size", "#{a}.object_id.is_a?(Integer)",
            "{ #{a}.object_id => 1 }[#{b}.object_id]", "#{a}.dup.object_id == #{a}.object_id", "nil.object_id"])
    end
    "#{vars}ids = [o0, o1, o2].map(&:object_id)\n#{asks.map { "p #{_1}\n" }.join}"
  end

  def ivars
    names = %w[@a @b @c @d]
    writes = Array.new(2 + @rng.rand(3)) do
      v = pick(names)
      pick(["#{v} = #{int}", "#{v} ||= #{int}", "#{v} = #{int} if f", "#{v}, #{pick(names)} = 1, 2", "#{v} = (#{pick(names)} = 1)", "(#{v} = 1) unless f", "f ? (#{v} = 1) : (#{pick(names)} = 2)", "2.times { #{v} = 1 }",
            "[1].each { |x| x }"])
    end
    sub = pick(["", "class IvB < IvA\n  def initialize(f)\n    #{pick(["@e = 1; super", "super; @e = 1", "@a = 1; super; @f = 2"])}\n  end\nend\np IvB.new(true).instance_variables\n"])
    "class IvA\n  def initialize(f)\n    #{writes.join("\n    ")}\n  end\n  attr_writer :z\n  def names = instance_variables\nend\n" \
      "p IvA.new(true).instance_variables, IvA.new(nil).names\n#{sub}a = IvA.new(false)\na.z = 1\np a.instance_variables.size, a.names\n"
  end

  def text = pick(['"b"', '"d"', '"abc"', '""'])

  def clamp
    a, b = [text, text].then { @rng.rand < 0.8 ? _1.sort : _1 }
    ends = pick(["lo, hi", "lo, hi", "lo..hi", "lo...hi", "lo, nil", "nil, hi", "lo.."])
    "lo = +#{a}\nhi = +#{b}\nx = +#{text}\nbegin\n  r = x.clamp(#{ends})\n  r << \"!\"\n  p r, x, lo, hi, r.equal?(x)\nrescue => e\n  p e.class, e.message\nend\np 7.clamp(1, #{int + 1}), 0.5.clamp(1, 2)\n"
  end

  def safe_calls
    v = pick(["nil", "[3, 1]", "\"xy\"", "4", "SafeN.new(nil)", "SafeN.new(SafeN.new(2))"])
    calls = { "nil" => %w[size first upcase], "[3, 1]" => %w[size first&.succ sort&.first map(&:succ) last], "\"xy\"" => %w[size upcase&.size slice(0) concat("a")], "4" => %w[succ&.to_s abs +(1)] }
              .fetch(v, %w[n n&.n n&.n&.n bump&.n put(3)&.succ])
    "class SafeN\n  attr_accessor :n\n  def initialize(n) = @n = n\n  def bump = (print \"b\"; self)\n  def put(x) = @n.nil? ? nil : x\n  def own = self&.hidden\n  private\n  def hidden = @n\nend\np SafeN.new(1).own\nv = #{v}\n" +
      Array.new(3) { "p v&.#{pick(calls)}\n" }.join + "r = v&.then { |w| w.nil? }
p r\n"
  end

  def redo_blocks
    each = pick(["#{ints}.each { |x|", "3.times { |x|", "#{ints}.map { |x|", "[[1, 2], [3, 4]].each { |x, y|"])
    "n = 0\nr = #{each}\n  n += 1\n  p [x, n]\n  #{pick(["redo if n == #{1 + int}", "redo if n.odd? && n < 6", "next 9 if x == 1\n  redo if n < 3", "break :b if n == 4\n  redo if x == 1"])}\n  x\n}\np r, n\n"
  end

  def loops = "e = loop\np e.class\ni = 0\nr = e.each { i += 1; break i * 2 if i > #{int} }\np r\n"

  def bytes
    s = pick(['"hello"', '"あいう"', '"aéb"'])
    range = pick(["#{int}, #{int}", "#{int}..#{int + 1}", "#{int}...#{int + 2}", "-#{1 + int}, 1", "#{int}..#{2**63 - 1}", "#{int}, #{2**63 - 1}"])
    "s = +#{s}\nbegin\n  p s.bytesplice(#{range}, #{pick(['"X"', '""', '"é"'])}), s\nrescue => e\n  p e.class, e.message\nend\np s.dump.undump, #{pick(['"a\\\\tb\\\\n"', '"\\\\u3042"', '"q"'])}.dump.undump\n"
  end

  def calls
    a, b = int, int
    Array.new(3) do
      pick(["p Range.new(#{a}, #{b}), Range.new(#{a}, #{b}, true).to_a", "p Hash([]), Hash(nil), Hash({ a: #{a} })", "p Comparable === #{a}, Enumerable === [#{b}], Kernel === nil, Enumerable === #{a}",
            "p #{ints}.chain(#{ints}).to_a", "p #{ints}.map(&:itself), #{ints}.group_by(&:itself)", "p #{pick(['"aé"', '"かき"', '""'])}.each_grapheme_cluster.to_a", "p 1.5r, 0.25r + #{a}",
            "\"k=v\" =~ /(\\w)=(\\w)/\nw = #{1 + @rng.rand(2)}\np Regexp.last_match(w)"])
    end.join("\n") + "\n"
  end

  def errors
    k, up = pick([%w[NotImplementedError ScriptError], %w[LoadError ScriptError], %w[SecurityError Exception], %w[RegexpError StandardError], %w[ScriptError Exception]])
    "begin\n  raise #{k}#{pick(["", ", \"m\""])}\nrescue #{pick([k, up])} => e\n  p e, e.message, e.is_a?(StandardError), e.is_a?(#{up})\nend\nbegin\n  begin\n    raise #{k}, \"x\"\n  rescue => e\n    p 1\n  end\nrescue Exception => e\n  p e.class\nend\n"
  end
end

rng = Random.new(seed)
RandomCompare.compare("small-forms-check", seed, Array.new(count) { SmallFormsProgram.new(rng).source })
