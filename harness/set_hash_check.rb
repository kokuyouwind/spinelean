# frozen_string_literal: true

# 要素を同一性で比べる Set（compare_by_identity）、Set の freeze・frozen?、Hash をキーにする Hash のランダムな差分テスト
# （docs/decisions/2026-12-23-set-hash-rest.md）。
#
# 中身の等しい別々の Array・Hash・String と数・Symbol を要素やキーにして、読むメソッドと書き換えるメソッドをランダムに呼ぶプログラムを作る。
# 呼び出しの値、例外のクラスとメッセージ、呼んだ後の中身を、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）で比べる。
# Spinel が CRuby と違う形（入れ子の Set のない凍結した Set の flatten!、map! のあるプログラムの to_set の同一性）は --cruby-only だけで作る。
#
#   harness/set_hash_check.rb [--seed N] [--count N] [--cruby-only]

require_relative "runners"

seed = 1
count = 240
cruby_only = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--cruby-only" then cruby_only = true
  else abort "usage: harness/set_hash_check.rb [--seed N] [--count N] [--cruby-only]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }

# 中身の等しい組がある要素。a と b、h と g、s と t は、中身が等しい別々のオブジェクト
POOL = %w[a b c h g s t 1 2 :k nil].freeze
SETUP = "  a = [1]\n  b = [1]\n  c = [2, 3]\n  h = {x: 1, y: 2}\n  g = {y: 2, x: 1}\n  s = \"p\" + \"q\"\n  t = \"p\" + \"q\"\n"
elem = -> { pick.(POOL) }
list = ->(max = 4) { "[#{Array.new(rng.rand(0..max)) { elem.() }.join(', ')}]" }
# ふつうの Set は String を複製して持つ。それを同一性で比べる Set に入れると、同じ複製かどうかが意味論の値から決まらないので、
# ふつうの Set から移す要素には String を入れない
plain = -> { "[#{Array.new(rng.rand(0..4)) { pick.(POOL - %w[s t]) }.join(', ')}]" }
ident = -> { rng.rand(3).zero? ? "Set.new(#{plain.()}).compare_by_identity" : "Set.new.compare_by_identity.merge(#{list.()})" }
# 引数にする Set（半分は同一性で比べる）
other = -> { rng.rand(2).zero? ? "Set.new(#{plain.()})" : ident.() }
arg = -> { rng.rand(2).zero? ? list.() : other.() }

SET_READS = [
  -> { "x.include?(#{elem.()})" }, -> { "x === #{elem.()}" }, -> { "x.size" }, -> { "x.empty?" }, -> { "x.to_a" }, -> { "x | #{arg.()}" },
  -> { "x + #{arg.()}" }, -> { "x - #{arg.()}" }, -> { "x & #{arg.()}" }, -> { "x ^ #{arg.()}" }, -> { "x == #{other.()}" },
  -> { "x == x.dup" }, -> { "x <=> #{other.()}" }, -> { "x.subset?(#{other.()})" }, -> { "x.superset?(#{other.()})" },
  -> { "x.proper_subset?(#{other.()})" }, -> { "x > #{other.()}" }, -> { "x.intersect?(#{arg.()})" }, -> { "x.disjoint?(#{arg.()})" },
  -> { "(x | #{arg.()}).compare_by_identity?" }, -> { "(x - #{arg.()}).compare_by_identity?" }, -> { "(x & #{arg.()}).compare_by_identity?" },
  -> { "(x ^ #{arg.()}).compare_by_identity?" }, -> { "x.dup.compare_by_identity?" }, -> { "x.dup.frozen?" }, -> { "Set.new(x)" },
  -> { "x.flatten" }, -> { "x.map { |v| [v] }" }, -> { "x.count { |v| v == [1] }" }, -> { "x.select { |v| v == a }" },
  -> { "x.classify { |v| v == a }" }, -> { "x.first" }, -> { "x.each { |v| p v }.size" }, -> { "x.freeze.frozen?" }
].freeze
SET_WRITES = [
  -> { "x << #{elem.()}" }, -> { "x.add(#{elem.()})" }, -> { "x.add?(#{elem.()})" }, -> { "x.delete(#{elem.()})" }, -> { "x.delete?(#{elem.()})" },
  -> { "x.merge(#{arg.()})" }, -> { "x.merge(#{list.()}, #{list.()})" }, -> { "x.subtract(#{arg.()})" }, -> { "x.replace(#{arg.()})" },
  -> { "x.clear" }, -> { "x.reset" }, -> { "x.compare_by_identity" }, -> { "x.map! { |v| p v; v == b ? 1 : v }" },
  -> { "x.select! { |v| p v; v != a }" }, -> { "x.reject! { |v| p v; v == a }" }, -> { "x.keep_if { |v| p v; v != g }" },
  -> { "x.delete_if { |v| p v; v == #{elem.()} }" }, -> { "x.each { |v| x << #{elem.()} }.size" }, -> { "x.each { |v| x.compare_by_identity }.size" },
  -> { "x.merge(5)" }, -> { "x.subtract(nil)" }
].freeze
HASH_OPS = [
  -> { "x.store(#{elem.()}, 8)" }, -> { "x[#{elem.()}] = 9" }, -> { "x[#{elem.()}]" }, -> { "x.key?(#{elem.()})" }, -> { "x.fetch(#{elem.()}, 0)" },
  -> { "x.delete(#{elem.()})" }, -> { "x.fetch(#{elem.()})" }, -> { "x.merge({#{elem.()} => 5})" }, -> { "x.update({#{elem.()} => 6})" },
  -> { "x == {#{elem.()} => 1, #{elem.()} => 2}" }, -> { "x.rehash" }, -> { "x.keys" }, -> { "x.to_a" }, -> { "x.size" },
  -> { "{#{elem.()} => 1, #{elem.()} => 2, #{elem.()} => 3}" }, -> { "x.select { |k, v| v > 1 }" }, -> { "x.map { |k, v| [k, v] }.to_h" },
  -> { "{{#{elem.()} => #{elem.()}} => 1}" }, -> { "{x => 1}[{h => 1, a => 2}]" }, -> { "#{list.()}.uniq" }, -> { "#{list.()}.tally" },
  -> { "#{list.()}.group_by { |v| v }" }, -> { "#{list.()} - #{list.()}" }, -> { "#{list.()} | #{list.()}" }, -> { "#{list.()} & #{list.()}" },
  -> { "Set.new(#{list.(6)})" }, -> { "g[:z] = 3; x[g]" }, -> { "g[:z] = 3; x[{x: 1, y: 2, z: 3}]" }, -> { "x.eql?({h => 1, a => 2})" }
].freeze
CRUBY_ONLY = [-> { "x.flatten!" }, -> { "x.to_set.equal?(x)" }].freeze

one = lambda do
  if rng.rand(3).zero?
    pairs = POOL.sample(rng.rand(0..3), random: rng).map { "#{_1} => #{rng.rand(1..3)}" }
    ops = Array.new(3) { pick.(HASH_OPS).call }
    # 組が8個までの CRuby の Hash は hash の下位1バイトしか比べず、書き換えたキーが 1/256 で見つかってしまうので、9個足しておく
    # （docs/decisions/2026-12-20-array-keys.md）
    pairs += (10..18).map { "#{_1} => 0" } if ops.any? { _1.start_with?("g[") }
    recv = "{#{pairs.join(', ')}}"
    # キーにした後で書き換えた Hash のある表の `rehash` は意味論の対象外
    ops.delete("x.rehash") if ops.any? { _1.start_with?("g[") }
    last = "  p x\n"
  else
    recv = "#{rng.rand(3) > 0 ? ident.() : "Set.new(#{plain.()})"}#{'.freeze' if rng.rand(3).zero?}"
    ops = Array.new(3) { pick.(cruby_only && rng.rand(4).zero? ? CRUBY_ONLY : pick.([SET_READS, SET_WRITES])).call }
    last = "  p x, x.compare_by_identity?, x.frozen?\n"
  end
  body = ops.map do |op|
    *pre, op = op.split("; ") if op.start_with?("g[")
    "  begin\n    #{[*pre, "p(#{op})"].join("\n    ")}\n  rescue FrozenError, KeyError, RuntimeError, ArgumentError => e\n    puts \"\#{e.class}: \#{e.message}\"\n  end\n"
  end
  "#{SETUP}  x = #{recv}\n#{body.join}#{last}"
end

build = File.join(ROOT, "build", "set_hash_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  want = expected.stdout.lines
  got = actual.stdout.lines
  i = want.zip(got).index { |a, b| a != b } || want.size
  name = want[0, i + 1].grep(/\Acase/).last || got[0, i + 1].grep(/\Acase/).last
  puts "set-hash-check: #{label} が違う（#{name&.chomp}。#{expected.exc} / #{actual.exc}）:\n期待: #{want[i, 3]&.join}\n実際: #{got[i, 3]&.join}"
end

# メソッドを分けて、変数の型が混ざって Spinel の型推論が広がりすぎないようにする
prog = Array.new(count) { |i| "def case#{i}\n#{one.call}end\nputs \"case#{i}\"\ncase#{i}\n" }.join
path = File.join(build, "set_hash_#{seed}#{cruby_only ? '_cruby_only' : ''}.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "set-hash-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300)) unless cruby_only

abort "set-hash-check: 失敗" unless ok
puts "set-hash-check: ok（#{count} 個のメソッドで CRuby と意味論(cruby)#{cruby_only ? '' : '、Spinel と意味論(spinel)'} が一致）"
