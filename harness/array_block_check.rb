# frozen_string_literal: true

# Array のブロックをとるメソッドの続き（docs/decisions/2026-12-12-array-block-methods.md）のランダムな差分テスト。
#
# 小さな Integer の配列（と String の配列）で、map!・collect!・select!・filter!・keep_if・reject!・delete_if・each_index・
# sort_by!・ブロックつきの rindex・uniq!・min・max・bsearch・bsearch_index・combination・permutation を呼ぶプログラムを作って、
# CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。ブロックは値を記録し、ときどき break で抜ける
# （select! などは抜けたときに残りを詰める）。--cruby-only では、CRuby と意味論だけを比べ、Spinel が CRuby と違う形
# （ブロックの中で受け手の配列を書き換える形、数の引数に nil を渡す min・max・permutation、長さ1の配列の sort_by!・uniq!。
# reports/2026-12-12-array-sort-by-bang-single-yields.md・reports/2026-12-12-array-nil-count-typeerror.md）も足す。
#
#   harness/array_block_check.rb [--seed N] [--count N] [--cruby-only]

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
  else abort "usage: harness/array_block_check.rb [--seed N] [--count N] [--cruby-only]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }
# 長さ（Spinel との比べ方では1を除く。Spinel は長さ1の配列の sort_by!・uniq! でもブロックを呼ぶ）
len = ->(min, max) { n = rng.rand(min..max); n == 1 && !cruby_only ? 2 : n }
ints = ->(min = 0, max = 6) { Array.new(len.(min, max)) { rng.rand(-3..5) } }
lit = ->(xs) { "[#{xs.join(', ')}]" }
# 値を記録して真偽を返すブロックの本体（`s` に記録する）。ときどき break で抜ける
cond = -> { pick.(["x.odd?", "x > #{rng.rand(-2..4)}", "x == #{rng.rand(-1..3)}", "x.even? && x > 0", "nil", "true"]) }
brk = -> { rng.rand(4).zero? ? "break #{rng.rand(0..9)} if x == #{rng.rand(-1..4)}; " : "" }
# ブロックの中で受け手を書き換える文（--cruby-only）
mut = lambda do |g|
  return "" unless cruby_only && rng.rand(3).zero?
  pick.(["#{g} << 9 if #{g}.length < 8; ", "#{g}.pop if x == #{rng.rand(-1..3)}; ", "#{g}.shift if x == #{rng.rand(-1..3)}; ",
         "#{g}[0] = 7; "])
end

var = 0
arr_case = lambda do
  var += 1
  g = "g#{var}"
  s = "s#{var}"
  xs = ints.()
  head = "#{g} = #{lit.(xs)}\n#{s} = []\n"
  log = "#{s} << x; "
  case rng.rand(13)
  when 0
    f = pick.(%w[map! collect!])
    "#{head}p(#{g}.#{f} { |x| #{log}#{mut.(g)}#{brk.()}x * 2 + 1 })\np(#{g})\np(#{s})"
  when 1, 2
    f = pick.(%w[select! filter! keep_if reject! delete_if])
    "#{head}p(#{g}.#{f} { |x| #{log}#{mut.(g)}#{brk.()}#{cond.()} })\np(#{g})\np(#{s})"
  when 3
    "#{head}p(#{g}.each_index { |x| #{log}#{mut.(g)}#{brk.()}x })\np(#{s})"
  when 4
    ys = (-3..6).to_a.sample(len.(0, 6), random: rng)
    key = pick.(["-x", "x", "x * 3 - 1"])
    "#{g} = #{lit.(ys)}\n#{s} = []\np(#{g}.sort_by! { |x| #{log}#{key} })\np(#{g})\np(#{s})"
  when 5
    "#{head}p(#{g}.rindex { |x| #{log}#{mut.(g)}#{brk.()}#{cond.()} })\np(#{g})\np(#{s})"
  when 6
    "#{head}p(#{g}.uniq! { |x| #{log}#{mut.(g)}#{brk.()}x % #{rng.rand(1..4)} })\np(#{g})\np(#{s})"
  when 7
    f = pick.(%w[min max])
    body = pick.(["a <=> b", "b <=> a", "(a % 3) <=> (b % 3)", "a - b", "(a <=> b) * 2"])
    # Spinel は数の引数の nil を TypeError にする
    argp = cruby_only && rng.rand(4).zero? ? "(nil)" : ""
    "#{head}p(#{g}.#{f}#{argp} { |a, b| #{s} << [a, b]; #{body} })\np(#{s})"
  when 8
    f = pick.(%w[bsearch bsearch_index])
    ys = ints.().sort
    t = rng.rand(-3..6)
    body = pick.(["x >= #{t}", "x > #{t}", "#{t} <=> x", "x >= #{t} ? true : nil", "x < #{t} ? false : true",
                  "#{t} - x", "(#{t} - x) * 2.5", "x >= #{t} ? 0.0 : 1.0"])
    "#{g} = #{lit.(ys)}\n#{s} = []\np(#{g}.#{f} { |x| #{log}#{body} })\np(#{s})"
  when 9
    "#{head}p(#{g}.combination(#{rng.rand(-1..xs.length + 1)}) { |c| #{s} << c#{rng.rand(4).zero? ? "; break 5 if c.length > 1 && c[0] == c[1]" : ""} })\np(#{s})"
  when 10
    xs = ints.(0, 4)
    argp = pick.(["", "(#{rng.rand(-1..xs.length + 1)})"] + (cruby_only ? ["(nil)"] : []))
    "#{g} = #{lit.(xs)}\n#{s} = []\np(#{g}.permutation#{argp} { |c| #{s} << c })\np(#{s})"
  when 11
    strs = Array.new(len.(0, 5)) { pick.(%w["a" "bb" "c" "dd"]) }
    f = pick.(%w[map! select! reject! uniq! rindex])
    body = case f
           when "map!" then "x + \"z\""
           when "uniq!" then "x.length"
           else "x.length > 1"
           end
    "#{g} = #{lit.(strs)}\np(#{g}.#{f} { |x| #{body} })\np(#{g})"
  else
    # break の値と、抜けたあとの受け手
    f = pick.(%w[select! reject! keep_if delete_if map! each_index rindex uniq!])
    "#{head}p(#{g}.#{f} { |x| #{log}break #{rng.rand(0..9)} if #{s}.length == #{rng.rand(1..4)}; x.odd? })\np(#{g})\np(#{s})"
  end
end

cases = Array.new(count) { arr_case.call }

line = lambda do |src|
  "begin\n#{src}\nrescue ArgumentError => e\n  puts \"ArgumentError: \#{e.message}\"\nrescue TypeError => e\n  puts \"TypeError: \#{e.message}\"\nend\n"
end

build = File.join(ROOT, "build", "array_block_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "array-block-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

prog = cases.map(&line).join
path = File.join(build, cruby_only ? "cruby_only.rb" : "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "array-block-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300)) unless cruby_only

abort "array-block-check: 失敗" unless ok
puts "array-block-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)#{cruby_only ? "" : "、Spinel と意味論(spinel)"} が一致）"
