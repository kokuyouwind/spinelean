# frozen_string_literal: true

# Hash の select!・filter!・keep_if・reject!・delete_if と Integer#[] の2引数・Range（docs/decisions/2026-12-12-hash-bang-dig.md）、
# Array・Hash の dig（docs/decisions/2026-12-12-dig.md）のランダムな差分テスト。
#
# 小さな Hash で select! などを呼ぶプログラムと、Integer#[] を呼ぶプログラムを作って、CRuby と意味論（CRuby モード）、
# Spinel と意味論（Spinel モード）を比べる。ブロックはキーと値を記録し、ときどき break で抜け、ほかのキーの値を書き換え、
# 新しいキーを足そうとする（RuntimeError）。Integer#[] は、Spinel と比べるときは結果が int64 に収まるものと、始まりのない
# Range でないものだけにする（Spinel は int64 を越えると桁を落とし、始まりのない Range で余分な ArgumentError を出す。
# reports/2026-12-12-int-aref-beginless-range.md）。--cruby-only では CRuby と意味論だけを比べ、それらも足す。
#
#   harness/hash_bang_check.rb [--seed N] [--count N] [--cruby-only]

require_relative "runners"

seed = 1
count = 200
cruby_only = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--cruby-only" then cruby_only = true
  else abort "usage: harness/hash_bang_check.rb [--seed N] [--count N] [--cruby-only]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }
KEYS = %i[a b c d e f].freeze
hash_lit = lambda do
  # 空の Hash は Spinel の型推論がキーの型を決められず、ブロックの中の配列への追加をコンパイルで断ることがある（--cruby-only だけ）
  ks = KEYS.sample(rng.rand((cruby_only ? 0 : 1)..5), random: rng)
  "{#{ks.map { "#{_1}: #{rng.rand(-3..5)}" }.join(', ')}}"
end
cond = -> { pick.(["v.odd?", "v > #{rng.rand(-2..4)}", "k == :#{pick.(KEYS)}", "v.even? && v > 0", "nil", "true"]) }

var = 0
hash_case = lambda do
  var += 1
  g = "g#{var}"
  s = "s#{var}"
  z = "z#{var}"
  f = pick.(%w[select! filter! keep_if reject! delete_if])
  extra = +""
  extra << "break #{rng.rand(0..9)} if #{s}.length == #{rng.rand(1..4)}; " if rng.rand(4).zero?
  extra << "#{g}[:#{pick.(KEYS)}] = 7 if #{g}.key?(:#{pick.(KEYS)}); " if rng.rand(4).zero?
  extra << "#{g}[:z] = 1 if #{s}.length == #{rng.rand(1..3)}; " if rng.rand(8).zero?
  extra << "#{z} << #{g}.size; " if rng.rand(4).zero?
  "#{g} = #{hash_lit.()}\n#{s} = []\n#{z} = [0]\np(#{g}.#{f} { |k, v| #{s} << k; #{extra}#{cond.()} })\np(#{g})\np(#{s})\np(#{z})"
end

NUMS = [0, 1, 7, 56, 255, -1, -56, 1 << 40, -(1 << 40), (1 << 62) + 5].freeze
int_case = lambda do
  loop do
    n = pick.(NUMS)
    b = rng.rand(-6..66)
    e = rng.rand(-6..70)
    arg = case rng.rand(6)
          when 0, 1 then "#{b}, #{rng.rand(-3..70)}"
          when 2 then "#{b}..#{e}"
          when 3 then "#{b}...#{e}"
          when 4 then "#{b}.."
          else "#{pick.(['..', '...'])}#{e}"
          end
    src = "p((#{n})[#{arg}])"
    next if !cruby_only && arg.start_with?(".")
    r = begin
      eval("(#{n})[#{arg}]") # rubocop:disable Security/Eval
    rescue ArgumentError
      0
    end
    next if !cruby_only && !r.between?(-(1 << 63), (1 << 63) - 1)

    return src
  end
end

# dig: Hash と Array を入れ子にした値と、キーの並び。途中で Integer・String に dig を問い合わせる形（意味論の対象外）は作らない
leaf = -> { pick.(["1", "-2", ":s", "true", "nil", "1..2"]) }
nest = lambda do |depth|
  if depth.zero? || rng.rand(4).zero?
    leaf.()
  elsif rng.rand(2).zero?
    "{#{KEYS.sample(rng.rand(1..3), random: rng).map { "#{_1}: #{nest.(depth - 1)}" }.join(', ')}}"
  else
    "[#{Array.new(rng.rand(1..3)) { nest.(depth - 1) }.join(', ')}]"
  end
end
dig_case = lambda do
  loop do
    recv = rng.rand(2).zero? ? "{#{KEYS.sample(rng.rand(1..3), random: rng).map { "#{_1}: #{nest.(2)}" }.join(', ')}}" : "[#{nest.(2)}, #{nest.(2)}]"
    keys = Array.new(rng.rand(1..4)) { rng.rand(2).zero? ? ":#{pick.(KEYS)}" : rng.rand(-3..3).to_s }
    src = "p((#{recv}).dig(#{keys.join(', ')}))"
    begin
      eval(src.sub(/\Ap/, "")) # rubocop:disable Security/Eval
    rescue TypeError => e
      next if e.message.match?(/\A(Integer|String) |\Ano implicit conversion/) # 途中の値に dig がない・Array の添字が Integer でない（意味論の対象外）
    end
    return src
  end
end

cases = Array.new(count) do
  case rng.rand(4)
  when 0 then int_case.call
  when 1 then dig_case.call
  else hash_case.call
  end
end

line = lambda do |src|
  "begin\n#{src}\nrescue ArgumentError => e\n  puts \"ArgumentError: \#{e.message}\"\n" \
    "rescue RuntimeError => e\n  puts \"RuntimeError: \#{e.message}\"\n" \
    "rescue TypeError => e\n  puts \"TypeError: \#{e.message}\"\nend\n"
end

build = File.join(ROOT, "build", "hash_bang_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "hash-bang-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

prog = cases.map(&line).join
path = File.join(build, cruby_only ? "cruby_only.rb" : "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "hash-bang-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300)) unless cruby_only

abort "hash-bang-check: 失敗" unless ok
puts "hash-bang-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)#{cruby_only ? "" : "、Spinel と意味論(spinel)"} が一致）"
