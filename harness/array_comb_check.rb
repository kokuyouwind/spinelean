# frozen_string_literal: true

# Array の cycle・combination・permutation・repeated_combination・repeated_permutation・to_h
# （docs/decisions/2026-12-15-array-cycle-combination.md）のランダムな差分テスト。
#
# 小さな Integer の配列で、ブロックつきと（Enumerator の）to_a・first の形を呼ぶプログラムを作って、
# CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
#
#   harness/array_comb_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/array_comb_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }
num = -> { rng.rand(-4..6) }
ary = ->(n = 4) { "[#{Array.new(rng.rand(0..n)) { num.() }.join(', ')}]" }
size = -> { rng.rand(-1..3) }
picks = %w[combination permutation repeated_combination repeated_permutation]

array_case = lambda do
  x = ary.()
  case rng.rand(9)
  when 0
    # 終わらない cycle は、回った数でも抜ける
    "k = 0\np(#{x}.cycle(#{pick.([size.(), 'nil'])}) { |v| print v; k += 1; break v if v > #{num.()} || k > 7 })"
  when 1 then "p(#{x}.cycle(#{rng.rand(-1..2)}).to_a)\np(#{x}.cycle.first(#{rng.rand(0..5)}))"
  when 2
    # ブロックの中で配列を伸ばす（CRuby は回るたびにいまの長さまで渡す）
    "x = #{x}\nr = []\nx.cycle(#{rng.rand(1..2)}) { |v| r << v; x << v + 1 if x.length < #{rng.rand(1..5)} }\np(r)"
  when 3 then "p(#{x}.#{pick.(picks)}(#{size.()}).to_a)"
  when 4 then "y = #{x}.#{pick.(picks)}(#{size.()}) { |c| print c }\np(y)"
  when 5 then "p(#{x}.#{pick.(picks)}(#{rng.rand(1..3)}) { |c| break c if c.sum > #{num.()} })"
  when 6 then "p(#{x}.permutation.to_a)"
  when 7
    blk = pick.(["[v, v * 2]", "[v % 3, v]", "v", "[v]", "[v, v, v]"])
    # Spinel は空の配列リテラルのブロックつき to_h を断る（型が決まらない。T6 と同じ形）ので、要素を1つ以上にする
    y = "[#{num.()}#{x == '[]' ? '' : ", #{x[1..-2]}"}]"
    "p(#{y}.to_h { |v| #{blk} })"
  else
    pairs = "[#{Array.new(rng.rand(0..3)) { rng.rand(4).zero? ? num.().to_s : "[#{num.()}, #{num.()}]" }.join(', ')}]"
    "p(#{pairs}.to_h)"
  end
end

cases = Array.new(count) { array_case.call }

line = lambda do |src|
  "begin\n#{src}\nrescue ArgumentError => e\n  puts \"ArgumentError: \#{e.message}\"\n" \
    "rescue TypeError => e\n  puts \"TypeError: \#{e.message}\"\nend\n"
end

build = File.join(ROOT, "build", "array_comb_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "array-comb-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

prog = cases.map(&line).join
path = File.join(build, "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "array-comb-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300))

abort "array-comb-check: 失敗" unless ok
puts "array-comb-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)、Spinel と意味論(spinel) が一致）"
