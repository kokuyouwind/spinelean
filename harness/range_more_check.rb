# frozen_string_literal: true

# Integer の Range のメソッドの続き（docs/decisions/2026-12-12-range-methods.md）のランダムな差分テスト。
#
# 小さな Integer の Range（負の端・空の Range・`...` を含む）で、drop・one?・パターンつきの all?・any?・none?・count(v)・eql?・
# overlap?・bsearch（ブロックの値が true・false・nil・Integer・Float のもの）・grep・grep_v（ブロックあり・なし）を呼ぶプログラムを
# 作って、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
# min(n)・max(n)・ブロックつきの min・max・each_entry も混ぜる（docs/decisions/2026-12-13-range-minmax-n.md）。
# cycle（ブロックつきと to_a・first）、slice_before・slice_after（パターンとブロック、to_a）も混ぜる（docs/decisions/2026-12-15-range-cycle-slice.md）。
# --cruby-only では、CRuby と意味論だけを比べ、Spinel が CRuby と違う形（幅を省いたブロックつきの step と、始まりと終わりの符号が違う
# Range の bsearch、Spinel がコンパイルできない min・max のブロックの形）も混ぜる。
#
#   harness/range_more_check.rb [--seed N] [--count N] [--cruby-only]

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
  else abort "usage: harness/range_more_check.rb [--seed N] [--count N] [--cruby-only]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }
num = -> { rng.rand(-6..8) }
# 端が小さな Range（終わりが始まりより前の空の Range も作る）。bsearch 用に幅の広い Range も作る
range = lambda do |wide = false|
  # Spinel は始まりと終わりの符号が違うと真ん中の丸め方が CRuby と違う（試す順と、0 を返す値が複数あるときに返す値が変わる）ので、
  # Spinel と比べるときの bsearch の Range は負の数を含めない
  a = wide ? (cruby_only ? rng.rand(-60..20) : rng.rand(1..30)) : num.()
  b = wide ? a + rng.rand(-3..80) : a + rng.rand(-2..6)
  "(#{a}#{pick.(%w[.. ...])}#{b})"
end
# パターン（`===` で比べる）: Integer か Range
pat = -> { rng.rand(2).zero? ? num.().to_s : range.() }
cond = -> { k = num.(); pick.(["v > #{k}", "v.even?", "v == #{k}", "v < #{k}"]) }

range_case = lambda do
  r = range.()
  case rng.rand(18)
  when 0 then "p(#{r}.drop(#{rng.rand(-1..7)}))"
  when 1 then pick.(["p(#{r}.one?)", "p(#{r}.one? { |v| #{cond.()} })", "p(#{r}.one?(#{pat.()}))"])
  when 2 then "p(#{r}.#{pick.(%w[all? any? none?])}(#{pat.()}))"
  when 3 then "p(#{r}.count(#{pick.([num.().to_s, num.().to_s, '"a"', ':s', 'nil'])}))"
  when 4 then "p(#{r}.eql?(#{rng.rand(4).zero? ? num.() : range.()}))"
  when 5 then "p(#{r}.overlap?(#{rng.rand(6).zero? ? pick.([num.().to_s, '"a"', 'nil']) : range.()}))"
  when 6, 7
    w = range.(true)
    k = rng.rand(-60..100)
    blk = pick.(["v >= #{k}", "#{k} - v", "v > #{k} ? true : nil", "(#{k} - v) * 0.5", "v < #{k} ? false : 0"])
    "p(#{w}.bsearch { |v| print v, \" \"; #{blk} })"
  when 8 then "p(#{r}.bsearch { |v| \"x\" })"
  when 9, 10
    f = pick.(%w[grep grep_v])
    rng.rand(2).zero? ? "p(#{r}.#{f}(#{pat.()}))" : "p(#{r}.#{f}(#{pat.()}) { |v| print v; v * 10 })"
  # 負の n の ArgumentError のメッセージは Spinel が短い（"negative array size"）ので、Spinel と比べるときは負の n を入れない
  when 12 then "p(#{r}.#{pick.(%w[min max])}(#{rng.rand((cruby_only ? -1 : 0)..7)}))"
  when 13
    # Spinel は String を返すブロックと break のあるブロックをコンパイルできない（Float を返すブロックも）
    blks = ["print a, b; b <=> a", "a <=> b", "(a % 3) <=> (b % 3)", "a.abs <=> b.abs", "nil"]
    blks += ["\"x\"", "break a * 10", "1.5", "a - b"] if cruby_only
    "p(#{r}.#{pick.(%w[min max])} { |a, b| #{pick.(blks)} })"
  when 14
    # Spinel は break のあるブロックの each_entry を引数の位置に直接書くと、break しなかったときに要素の配列を返すので、
    # Spinel と比べるときは変数に入れてから出す
    call = "#{r}.each_entry { |v| print v; #{pick.(["v", "break v * 10 if v > #{num.()}"])} }"
    cruby_only ? "p(#{call})" : "x = #{call}\np(x)"
  when 15
    case rng.rand(4)
    when 0 then "p(#{r}.cycle(#{rng.rand(-1..3)}) { |v| print v })"
    when 1 then "p(#{r}.cycle(#{rng.rand(-1..3)}).to_a)"
    when 2 then "p(#{r}.cycle.first(#{rng.rand(0..9)}))"
    # 終わらない cycle は break で止める（空の Range ならブロックを呼ばずに nil）
    else "n = 0\np(#{r}.cycle#{pick.(["", cruby_only ? "(nil)" : ""])} { |v| print v; n += 1; break n * 10 if n > #{rng.rand(0..8)} })"
    end
  when 16, 17
    f = pick.(%w[slice_before slice_after])
    rng.rand(2).zero? ? "p(#{r}.#{f}(#{pat.()}).to_a)" : "p(#{r}.#{f} { |v| print v; #{cond.()} }.to_a)"
  else
    cruby_only ? "p(#{r}.step { |v| print v })" : "p(#{r}.eql?(#{r}))"
  end
end

cases = Array.new(count) { range_case.call }

line = lambda do |src|
  "begin\n#{src}\nrescue ArgumentError => e\n  puts \"ArgumentError: \#{e.message}\"\n" \
    "rescue TypeError => e\n  puts \"TypeError: \#{e.message}\"\nend\n"
end

build = File.join(ROOT, "build", "range_more_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "range-more-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

prog = cases.map(&line).join
path = File.join(build, cruby_only ? "cruby_only.rb" : "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "range-more-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300)) unless cruby_only

abort "range-more-check: 失敗" unless ok
puts "range-more-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)#{cruby_only ? "" : "、Spinel と意味論(spinel)"} が一致）"
