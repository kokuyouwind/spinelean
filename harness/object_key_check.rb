# frozen_string_literal: true

# オブジェクトを表示する・`eql?` で比べる・Hash のキーにする・つなぐ形のランダムな差分テスト
# （docs/decisions/2027-01-01-object-show-order-keys.md）。
#
# 自作の `eql?`・`hash`（呼ばれた順を記録するものも）・`inspect`（`super` も）・`to_s`・`to_ary` を持つクラス、Struct、Proc、例外、
# `x.hash` の値などを、配列・Hash・Struct の入れ子にして比べ、キーにし、表示する。1本ずつ CRuby と意味論（CRuby モード）で比べ、
# 最後まで動いたものは Spinel とも比べる。
#
#   harness/object_key_check.rb [--seed N] [--count N]

require_relative "random_compare"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/object_key_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }
some = ->(n, &f) { Array.new(n) { f.call } }

T = <<~'RUBY'
  def t
    yield
  rescue UncaughtThrowError, StandardError => e
    puts "#{e.class}: #{e.message}"
  end
RUBY
KEY = <<~'RUBY'
  class E
    attr_reader :n
    def initialize(n) = @n = n
    def eql?(o) = o.is_a?(E) && n == o.n
    def ==(o) = o.is_a?(E) && n == o.n
    def hash = n.hash
    def inspect = "E#{n}"
  end
  S = Struct.new(:a, :b)
RUBY
LOG = <<~'RUBY'
  $log = []
  class L
    attr_reader :n
    def initialize(n) = @n = n
    def hash
      $log << "h#{@n}"
      @n % 3
    end
    # ハッシュ値が違うキーの eql? は記録しない。小さい Hash では、CRuby がハッシュ値の一部だけを先に比べるので、起動ごとの乱数で呼ばれることがある
    def eql?(o)
      $log << "e#{@n}" if o.is_a?(L) && @n % 3 == o.n % 3
      o.is_a?(L) && @n == o.n
    end
    def inspect = "L#{@n}"
  end
RUBY
TEXT = <<~'RUBY'
  class J
    def initialize(v) = @v = v
    def to_s = "J#{@v}"
  end
RUBY
PAIR = <<~'RUBY'
  class Pair
    def initialize(k, v)
      @k = k
      @v = v
    end
    def to_ary = [@k, @v]
  end
RUBY
WALK = <<~'RUBY'
  class V
    include Comparable
    attr_reader :n
    def initialize(n) = @n = n
    def succ = V.new(n + 1)
    def <=>(o) = n <=> o.n
    def +(k) = V.new(n + k)
    def inspect = "V#{n}"
  end
RUBY
ROOT_TEXT = <<~'RUBY'
  class P
    def initialize(a, b)
      @a = a
      @b = b
    end
    def inspect = super
    def to_s = super
  end
  class Q < P
    def inspect = "Q(#{super})"
    def to_s = "q" + super
  end
  def norm(s) = s.gsub(/0x\h+/, "X")
RUBY

# E・S を含む入れ子の値
value = lambda do |depth = 2|
  plain = ["1", "1.0", "2", '"a"', ":a", "nil", "true", "1r", "(1..2)", "E.new(1)", "E.new(1)", "E.new(2)"]
  next pick.(plain) if depth.zero? || rng.rand(3).zero?

  case rng.rand(4)
  when 0, 1 then "[#{some.(rng.rand(3)) { value.(depth - 1) }.join(', ')}]"
  when 2 then "{ #{some.(rng.rand(1..2)) { "#{pick.(%w[:k :m 1 E.new(1)])} => #{value.(depth - 1)}" }.uniq { _1[/\A.*? =>/] }.join(', ')} }"
  else "S.new(#{value.(depth - 1)}, #{value.(0)})"
  end
end
# キーだけに使える値
other = -> { pick.(["pr", "proc { 2 }", "StandardError.new(\"a\")", "1.hash", "\"a\".hash", "[1].hash", "E", "Time.at(0)", "nil"]) }
key = -> { rng.rand(3).zero? ? other.call : value.(1) }

FAMILIES = {
  eql: [KEY, lambda {
    a = value.call
    b = rng.rand(3).zero? ? a : value.call
    "t { p same?(#{a}, #{b}), same?(#{b}, #{a}) }"
  }],
  keys: [KEY, lambda {
    h = "h = { #{some.(rng.rand(1..3)) { "#{key.call} => #{rng.rand(9)}" }.join(', ')} }"
    ask = some.(3) do
      k = key.call
      pick.(["h[#{k}]", "h.key?(#{k})", "h.fetch(#{k}, :no)", "h.delete(#{k})", "(h[#{k}] = 7)", "h.values_at(#{k}, #{key.call})", "h.slice(#{k}, #{key.call}).size",
             "h.except(#{k}).size", "h.fetch_values(#{k})", "[#{k}, #{key.call}].uniq.size", "(h.rehash).equal?(h)"])
    end
    "t do\n  #{h}\n#{ask.map { "  p(#{_1})\n" }.join}  p h.size\nend"
  }],
  # 中身を変えたキーを rehash の前に探すと、CRuby では 256 回に1回くらい見つかる（小さい Hash は `hash` の下の8ビットだけを比べる）
  rehash: [KEY, lambda {
    "t do\n  k = [#{value.(1)}]\n  m = [#{value.(1)}]\n  h = { k => 1, m => 2, 3 => 4 }\n  k #{pick.(['<< 1', '.clear', '.replace(m)', '.freeze'])}\n  p h.rehash.equal?(h), h[k], h[m], h.size, h\nend"
  }],
  log: [LOG, lambda {
    size = pick.([0, 1, 2, 3, 7, 8, 9])
    ask = some.(2) { n = rng.rand(10); pick.(["h[L.new(#{n})]", "h.key?(L.new(#{n}))", "(h[L.new(#{n})] = 1)", "h.delete(L.new(#{n}))", "h.fetch(L.new(#{n}), :no)", "h[l]"]) }
    "t do\n  $log.clear\n  l = L.new(#{rng.rand(9)})\n  h = {}\n  #{size}.times { |i| h[#{pick.(['i', 'L.new(i)'])}] = i }\n  h[l] = 0\n#{ask.map { "  p(#{_1})\n" }.join}  p $log, h.size\nend"
  }],
  join: [TEXT, lambda {
    xs = some.(rng.rand(4)) { pick.(["J.new(1)", "J.new(:b)", "1", '"s"', "nil", ":y", "[J.new(2), 3]", "1.5"]) }
    sep = pick.(['","', '","', '""', "nil", "1", "1.5", ":a", "true", "false", "[1]", "{}", "(1..2)", "2r"])
    pick.(["t { p [#{xs.join(', ')}].join(#{sep}) }", "t { p [#{xs.join(', ')}] * #{pick.(['","', '"-"', '""'])} }", "t { p format(\"%s|%-4s\", #{pick.(['J.new(1)', '2'])}, J.new(3)) }"])
  }],
  pairs: [PAIR, lambda {
    xs = some.(rng.rand(1..3)) { pick.(["Pair.new(1, 2)", "Pair.new(:a, [3])", "[4, 5]", "[6]", "7"]) }
    pick.(["t { p [#{xs.join(', ')}].to_h }", "t { p [#{xs.join(', ')}].join(\"-\") }", "t { p [#{xs.join(', ')}] * \"+\" }", "t { p [1].eql?(Pair.new(1, 2)), [1, 2] == Pair.new(1, 2) }"])
  }],
  walk: [WALK, lambda {
    r = pick.(["(V.new(1)..V.new(4))", "(V.new(1)...V.new(3))", '(+"a"..+"d")', '("a".."c")', "(V.new(2)..)", '(+"a"..)'])
    e = pick.(["#{r}.step(#{pick.([1, 2, 3])})", "(#{r} % #{pick.([1, 2])})", "#{r}.each"])
    pick.(["t { p #{e} }", "t { puts #{e}.inspect }", "t { p #{e}.with_index(1), #{e}.size }", "t { p #{e}.each_slice(2) }", "t { p [#{e}], \"\#{#{e}.inspect}\" }", "t { p #{e}.first(2) }",
           "t { p #{e}.next, #{e}.class }"])
  }],
  root: [ROOT_TEXT, lambda {
    o = "#{pick.(%w[P Q])}.new(#{pick.(['1', '"a"', '[1, :b]', 'nil', '{ k: 1.5 }'])}, #{pick.(['2', '"é"', ':c'])})"
    pick.(["t { p norm(#{o}.inspect) }", "t { p norm(#{o}.to_s) }", "t { p norm(\"<\#{#{o}}>\") }", "t { s = #{o}.inspect; s << \"!\"; p norm(s) }", "t { p norm([#{o}].inspect) }"])
  }],
  match: [KEY, lambda {
    v = value.call
    pat = pick.(["[*, 9, *]", "[Integer, String]", "{ k: 9 }", "[E]", "^w", "[*, ^w, *]", "9 | 8", "S[a: 9]"])
    "t { w = #{value.(1)}; (#{v}) => #{pat}; p :ok }"
  }],
  tags: ["", lambda { "t { throw #{pick.(['nil', 'true', 'false', '3', ':a', '"s"', '[1]', '(1..2)'])} }" }],
  lacks: ["", lambda {
    "t { p #{pick.(['[1, 2].each', '(1..3).each', '{ a: 1 }.each', '[1].map', '3.times'])}.#{pick.(%w[join last at(0) flatten fetch(0) sample shuffle values_at(0) push(1)])} }"
  }],
  steps: ["", lambda {
    "t { p #{pick.(%w[1 2 1.5])}.step(#{pick.(['10', '9.5', 'nil'])}, by: #{pick.(%w[3 2 0.5 -1])})#{pick.(['', '.inspect', '.first(2)', '.size'])} }"
  }]
}.freeze

sources = Array.new(count) do
  names = FAMILIES.keys.sample(rng.rand(1..2), random: rng)
  heads = names.map { FAMILIES[_1][0] }.uniq
  body = names.flat_map { |n| some.(rng.rand(2..3)) { FAMILIES[n][1].call } }
  uses = body.join.include?("same?(") ? "def same?(a, b) = a.eql?(b)\n" : ""
  "#{T}#{heads.join}#{uses}#{"pr = proc { 1 }\n" if body.any? { _1.match?(/\bpr\b/) }}#{body.shuffle(random: rng).join("\n")}\n"
end
RandomCompare.compare("object-key-check", seed, sources)
