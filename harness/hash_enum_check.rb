# frozen_string_literal: true

# Hash の Enumerable のメソッドの続きと、Hash が自分で定義するブロックつきのメソッド（docs/decisions/2026-12-13-hash-enum-methods.md）の
# ランダムな差分テスト。
#
# 小さな Hash（空の Hash・Integer のキー・Symbol のキー）で、drop・one?・grep・grep_v・min・max・each_entry・each_key・each_value・
# transform_values・transform_keys・transform_values!・transform_keys!（break つきのブロックも）を呼ぶプログラムを作って、
# CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
# --cruby-only では、CRuby と意味論だけを比べ、Spinel が CRuby と違う形も混ぜる（空の Hash リテラル、Symbol のキーの Hash の
# transform_keys でキーの型を一部だけ変えるもの・Integer のキーを作るもの、キーの型を変える・まだ読んでいないキーと重なる transform_keys!、break のある
# transform_values!。非公開の下書きの reports/2026-12-13-hash-transform-*.md と T6）。
#
#   harness/hash_enum_check.rb [--seed N] [--count N] [--cruby-only]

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
  else abort "usage: harness/hash_enum_check.rb [--seed N] [--count N] [--cruby-only]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }
num = -> { rng.rand(-3..6) }
SYMS = %i[a b c d e].freeze
# Integer のキーの Hash か Symbol のキーの Hash（0〜4 個の組）
hash = lambda do |int = rng.rand(2).zero?|
  n = rng.rand((cruby_only ? 0 : 1)..4)
  if int
    ks = (0..6).to_a.sample(n, random: rng)
    "{ #{ks.map { |k| "#{k} => #{num.()}" }.join(", ")} }"
  else
    ks = SYMS.sample(n, random: rng)
    "{ #{ks.map { |k| "#{k}: #{num.()}" }.join(", ")} }"
  end
end
# パターン（`===` で比べる）: 組の配列・Integer
pat = -> { pick.(["[:a, #{num.()}]", "[#{rng.rand(0..6)}, #{num.()}]", num.().to_s]) }
cond = -> { k = num.(); pick.(["v > #{k}", "v.even?", "v == #{k}"]) }
# Spinel と比べるときは、キーの型を全部変えるか変えないものだけ（一部だけ変えると値が化ける）
key_expr = lambda do |int|
  pick.(["k", "k.to_s", ":same"] + (cruby_only ? ["k == :a || k == 0 ? :z : k", "[k].size"] : [int ? "k * 3" : "k == :a ? :z : k"]))
end
# 型を変えない transform_keys! のキーの式（Spinel と比べるときは、まだ読んでいないキーと重ならないものだけ）
bang_key = lambda do |int|
  if int
    pick.(cruby_only ? ["k + 1", "k - 1", "k * 2", "k % 3", "k", "k.to_s", ":z"] : ["k", "k * 10 + 100", "-k - 1"])
  else
    pick.(cruby_only ? ["k", ":same", "k == :a ? :b : k", "k.to_s", "[k].size"] : ["k", ":same", "k == :a ? :z : k"])
  end
end
brk = -> { rng.rand(3).nonzero? ? "" : "break #{num.()} if v.to_s.size > 1; " }

hash_case = lambda do
  h = hash.()
  case rng.rand(14)
  when 0 then "p(#{h}.drop(#{rng.rand(-1..5)}))"
  when 1 then pick.(["p(#{h}.one?)", "p(#{h}.one? { |k, v| #{cond.()} })", "p(#{h}.one? { |kv| kv[1] > #{num.()} })",
                     "p(#{h}.one?(#{pat.()}))"])
  when 2, 3
    f = pick.(%w[grep grep_v])
    rng.rand(2).zero? ? "p(#{h}.#{f}(#{pat.()}))" : "p(#{h}.#{f}(#{pat.()}) { |kv| print kv; kv[1] * 10 })"
  when 4 then "p(#{h}.#{pick.(%w[min max])})"
  when 5 then "x = #{h}.each_entry { |v| print v; #{cruby_only ? pick.(["v", "break v if v[1] > #{num.()}"]) : "v"} }\np(x)"
  when 6, 7
    f = pick.(%w[each_key each_value])
    "x = #{h}.#{f} { |v| #{brk.()}print v, \" \" }\np(x)"
  when 8 then "p(#{h}.transform_values { |v| #{brk.()}v * #{num.()} })"
  when 9
    int = rng.rand(2).zero?
    "p(#{hash.(int)}.transform_keys { |k| #{key_expr.(int)} })"
  when 10 then "h = #{h}\np(h.transform_values! { |v| #{cruby_only ? brk.() : ""}v + #{num.()} })\np(h)"
  else
    int = rng.rand(2).zero?
    "h = #{hash.(int)}\np(h.transform_keys! { |k| #{bang_key.(int)} })\np(h)"
  end
end

cases = Array.new(count) { hash_case.call }

line = lambda do |src|
  "begin\n#{src}\nrescue ArgumentError => e\n  puts \"ArgumentError: \#{e.message}\"\n" \
    "rescue TypeError => e\n  puts \"TypeError: \#{e.message}\"\nend\n"
end

build = File.join(ROOT, "build", "hash_enum_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "hash-enum-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

prog = cases.map(&line).join
path = File.join(build, cruby_only ? "cruby_only.rb" : "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "hash-enum-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300)) unless cruby_only

abort "hash-enum-check: 失敗" unless ok
puts "hash-enum-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)#{cruby_only ? "" : "、Spinel と意味論(spinel)"} が一致）"
