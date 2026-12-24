# frozen_string_literal: true

# `==`・`eql?`・`hash` を定義したクラスと Struct・Data のオブジェクトを、Hash のキー・Set の要素・配列の要素にしたランダムな差分テスト
# （docs/decisions/2026-12-24-value-object-keys.md）。
#
# 中身の等しい別々のオブジェクトを、`hash` の書き方が違うクラスごとに作り、キーや要素を比べるメソッドをランダムに呼ぶプログラムを作る。
# 4つに1つは、数とも等しくなるオブジェクトに数の `===`（`case`・`any?(2)`・`grep(2)` など）を使う
# （docs/decisions/2026-12-24-number-case-equality.md。CRuby とだけ比べる）。呼び出しの値、例外のクラスとメッセージ、呼んだ後の中身を、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）で比べる。
#
#   harness/value_key_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 160
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/value_key_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }

CLASSES = <<~RUBY
  require "set"

  # hash は要素の並びから作る
  class P
    attr_reader :x, :y
    def initialize(x, y); @x = x; @y = y; end
    def ==(o) = o.is_a?(P) && @x == o.x && @y == o.y
    def eql?(o) = self == o
    def hash = [@x, @y].hash
  end

  # hash はいつも同じ数
  class C
    attr_reader :x, :y
    def initialize(x, y); @x = x; @y = y; end
    def ==(o) = o.is_a?(C) && @x == o.x && @y == o.y
    alias eql? ==
    def hash = 7
  end

  # hash は計算した数
  class M
    attr_reader :x, :y
    def initialize(x, y); @x = x; @y = y; end
    def ==(o) = o.is_a?(M) && @x == o.x && @y == o.y
    def eql?(o) = o.is_a?(M) && @x.eql?(o.x) && @y.eql?(o.y)
    def hash
      h = 17
      h = h * 31 + @x.hash
      h ^ @y.hash
    end
  end

  # x だけで比べる。== は定義しない
  class K
    attr_reader :x, :y
    def initialize(x, y); @x = x; @y = y; end
    def eql?(o) = o.is_a?(K) && @x == o.x
    def hash = @x.hash
  end

  # x だけで比べる。Hash のキーとしては同じオブジェクトだけが等しい
  class E
    attr_reader :x, :y
    def initialize(x, y); @x = x; @y = y; end
    def ==(o) = o.is_a?(E) && @x == o.x
  end

  # 数とも比べる。`==` を呼ばれるたびに出力する
  class Q
    attr_reader :x, :y
    def initialize(x, y); @x = x; @y = y; end
    def ==(o)
      puts "Q== " + show(o)
      o.is_a?(Q) ? @x == o.x : @x == o
    end
  end

  # 数とも比べる Comparable
  class L
    include Comparable
    attr_reader :x, :y
    def initialize(x, y); @x = x; @y = y; end
    def <=>(o) = o.is_a?(L) ? @x <=> o.x : (o.is_a?(Integer) || o.is_a?(Float) ? @x <=> o : nil)
  end

  S = Struct.new(:x, :y)
  D = Data.define(:x, :y)

  def show(v)
    if v.is_a?(Array) then "[" + v.map { |e| show(e) }.join(", ") + "]"
    elsif v.is_a?(Hash) then "{" + v.map { |k, e| show(k) + " => " + show(e) }.join(", ") + "}"
    elsif v.is_a?(Set) then "Set" + show(v.to_a)
    elsif v.is_a?(P) then "P" + v.x.to_s + v.y.to_s
    elsif v.is_a?(C) then "C" + v.x.to_s + v.y.to_s
    elsif v.is_a?(M) then "M" + v.x.to_s + v.y.to_s
    elsif v.is_a?(K) then "K" + v.x.to_s + v.y.to_s
    elsif v.is_a?(E) then "E" + v.x.to_s + v.y.to_s
    elsif v.is_a?(Q) then "Q" + v.x.to_s + v.y.to_s
    elsif v.is_a?(L) then "L" + v.x.to_s + v.y.to_s
    else v.inspect
    end
  end
RUBY

# キーにできるもの（E は同じオブジェクトかどうかだけで決まる）と、`==` で比べるもの
KEYED = %w[P C M K S D].freeze
EQUAL = %w[P C M E S D].freeze
# 数と等しいことがあり、数の `===` に呼ばれるもの
NUMERIC = %w[Q L].freeze
# 計算した hash の値どうしの比較（M・C）と、Data の `eql?` を直に呼ぶ形は意味論の対象外
one = lambda do |numeric|
  hashing = !numeric && rng.rand(3) > 0
  kinds = (numeric ? NUMERIC : hashing ? KEYED : EQUAL).sample(rng.rand(1..2), random: rng)
  obj = -> { "#{pick.(kinds)}.new(#{rng.rand(1..2)}, #{rng.rand(1..2)})" }
  setup = "  a = #{obj.()}\n  b = #{obj.()}\n  c = #{obj.()}\n"
  # 数は変数に入れて渡すこともある（読むときにリテラルと区別する形がある）
  num = -> { pick.(%w[1 2 1.0 2.5 n f]) }
  setup += "  n = #{rng.rand(1..2)}\n  f = #{pick.(%w[1.0 2.0 2.5])}\n" if numeric
  elem = -> { numeric && rng.rand(2).zero? ? num.() : rng.rand(6).zero? ? pick.(%w[1 :k nil "s"]) : pick.([-> { pick.(%w[a b c]) }, obj]).call }
  list = ->(n = 4) { "[#{Array.new(rng.rand(1..n)) { elem.() }.join(', ')}]" }
  ops =
    if hashing
      [-> { "x[#{elem.()}]" }, -> { "x[#{elem.()}] = 9" }, -> { "x.store(#{elem.()}, 8)" }, -> { "x.key?(#{elem.()})" },
       -> { "x.fetch(#{elem.()}, 0)" }, -> { "x.delete(#{elem.()})" }, -> { "x.include?(#{elem.()})" }, -> { "x.size" }, -> { "x.keys" },
       -> { "{#{elem.()} => 1, #{elem.()} => 2}" }, -> { "#{list.()}.uniq" }, -> { "#{list.()}.tally" }, -> { "#{list.()}.group_by { |v| v }" },
       -> { "Set.new(#{list.()})" }, -> { "Set.new(#{list.()}).include?(#{elem.()})" }, -> { "(Set.new(#{list.()}) << #{elem.()}).size" },
       *(kinds - %w[P K S D] == [] ? [-> { "a.hash == b.hash" }, -> { "a.hash == c.hash" }] : []),
       *(kinds.include?("D") ? [] : [-> { "a.eql?(#{pick.(%w[a b c])})" }]),
       -> { "x.map { |k, v| v }" }, -> { "x.select { |k, v| v > 1 }" }, -> { "x.to_a" }]
    elsif numeric
      any = -> { pick.(%w[a b c]) }
      pats = ->(sep) { Array.new(rng.rand(1..3)) { pick.([num, -> { pick.(%w[String "s" :k nil]) }]).call }.join(sep) }
      [-> { "#{num.()} === #{elem.()}" }, -> { "x.#{pick.(%w[any? all? none? one?])}(#{num.()})" }, -> { "x.#{pick.(%w[grep grep_v])}(#{num.()})" },
       -> { "(case #{any.()} when #{pats.(', ')} then 1 when #{num.()} then 2 else 3 end)" },
       -> { "(case #{any.()}; in #{pats.(' | ').gsub(/\b[nf]\b/) { "^#{_1}" }} then 1; else 3; end)" },
       # 数だけの配列に Float があると `==` で比べる結果を決めない（NaN）ので、オブジェクトを混ぜる。`index` は、出力する `==` で自分自身を探すと対象外
       -> { "[#{elem.()}, #{any.()}, #{elem.()}].#{pick.(%w[include? count index rindex delete])}(#{pick.([num, obj]).call})" },
       -> { "[[a, 1], [b, 2]].assoc(#{num.()})" }]
    else
      [-> { "a == #{elem.()}" }, -> { "a != #{elem.()}" }, -> { "#{elem.()} == b" }, -> { "x.include?(#{elem.()})" }, -> { "x.index(#{elem.()})" },
       -> { "x.count(#{elem.()})" }, -> { "x.rindex(#{elem.()})" }, -> { "x.delete(#{elem.()})" }, -> { "x.find_index(#{elem.()})" },
       -> { "x.select { |v| v == a }" }, -> { "x.reject { |v| v != b }" }, -> { "[[a, 1], [b, 2]].assoc(#{elem.()})" },
       -> { "[[1, a], [2, b]].rassoc(#{elem.()})" }, -> { "x.any? { |v| v == c }" }]
    end
  recv = hashing ? "{#{Array.new(rng.rand(0..3)) { "#{elem.()} => #{rng.rand(1..3)}" }.join(', ')}}" : list.()
  body = Array.new(3) { "  puts show(#{pick.(ops).call})\n" }.join
  "#{setup}  x = #{recv}\n#{body}  puts show(x)\n"
end

build = File.join(ROOT, "build", "value_key_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  want = expected.stdout.lines
  got = actual.stdout.lines
  i = want.zip(got).index { |a, b| a != b } || want.size
  name = want[0, i + 1].grep(/\Acase/).last || got[0, i + 1].grep(/\Acase/).last
  puts "value-key-check: #{label} が違う（#{name&.chomp}。#{expected.exc} / #{actual.exc}）:\n期待: #{want[i, 3]&.join}\n実際: #{got[i, 3]&.join}"
end

# メソッドを分けて、変数の型が混ざって Spinel の型推論が広がりすぎないようにする
methods = Array.new(count) { |i| "def case#{i}\n#{one.call(i % 4 == 3)}end\nputs \"case#{i}\"\ncase#{i}\n" }
path = File.join(build, "value_key_#{seed}.rb")
write = lambda do |ms|
  File.write(path, CLASSES + ms.join)
  JSON.generate(SpinelAst.program(File.read(path), path))
end
json = write.call(methods)
c = run_cruby(path, timeout: 60)
abort "value-key-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
# 数の `===` は、Spinel が違うことをする形が多い（tests/programs/number_case_equality_spinel_bugs*.rb）ので、CRuby とだけ比べる
json = write.call(methods.reject.with_index { |_, i| i % 4 == 3 })
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300))

abort "value-key-check: 失敗" unless ok
puts "value-key-check: ok（#{count} 個のメソッドで CRuby と意味論(cruby)、Spinel と意味論(spinel) が一致）"
