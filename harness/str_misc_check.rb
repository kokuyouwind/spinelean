# frozen_string_literal: true

# 添字の代入・upto・dump・書記素などの String のメソッド（docs/decisions/2026-12-13-string-misc.md）のランダムな差分テスト。
#
# 書き換えできる String の `[]=`（Integer・長さつき・Range・String の添字）・`upto`・`append_as_bytes`・`encode!`・`scrub!`と、
# `dump`・`dedup`・`encode`・`scrub`・`valid_encoding?`・`grapheme_clusters`・`each_grapheme_cluster` を呼ぶプログラムを作って、
# CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。--cruby-only では CRuby と意味論だけを比べ、
# Spinel が CRuby と違う形（`\r\n` を含む文字列の書記素、引数なしの `encode` の結果を書き換えるもの、`upto` の break の値、
# 始まりが先頭より前の終わりのある Range の `[]=`。下書きは reports/2026-12-13-str-*.md）も足す。
#
#   harness/str_misc_check.rb [--seed N] [--count N] [--cruby-only]

require_relative "runners"

seed = 1
count = 300
cruby_only = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--cruby-only" then cruby_only = true
  else abort "usage: harness/str_misc_check.rb [--seed N] [--count N] [--cruby-only]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }
ALPHA = ["a", "b", "l", "o", " ", "#", "{", "\"", "\\", "\n", "\r", "\t", "\e", "x"].freeze
pick_str = lambda do
  s = Array.new(rng.rand(0..7)) { pick.(ALPHA) }.join
  # Spinel は "\r\n" を2つの書記素に分ける（--cruby-only でだけ作る）
  s = s.gsub("\r\n", "\r") unless cruby_only
  s
end
pick_int = -> { rng.rand(-8..8) }
pick_end = -> { rng.rand(5).zero? ? "" : pick_int.call.to_s }
brk = ->(var) { rng.rand(4).zero? ? "k += 1; break #{var}.inspect if k == #{rng.rand(1..3)}; " : "" }

aset_case = lambda do
  s = pick.(["hello", "", "ab", "xyzw", "a b c"])
  t = pick.(["", "Q", "lo", "ZZZ"]).inspect
  idx =
    case rng.rand(5)
    when 0 then pick_int.call.to_s
    when 1 then "#{pick_int.call}, #{rng.rand(-1..6)}"
    when 2
      # Spinel は Range の始まりが先頭より前でも RangeError にしないことがある（`-3..5`・`-4...`。--cruby-only でだけ作る。
      # reports/2026-12-13-str-aset-range-before-start.md）
      e = pick_end.call
      a = cruby_only ? pick_int.call : rng.rand(-s.size..8)
      "#{a}#{pick.(%w[.. ...])}#{e}"
    when 3 then "..#{pick_int.call}"
    else pick.(["", "l", "lo", "b", "z", " "]).inspect
    end
  "x = +#{s.inspect}\nr = begin\n  x[#{idx}] = #{t}\nrescue IndexError\n  :index_error\nrescue RangeError\n  :range_error\nend\np r\np x"
end

upto_case = lambda do
  b, e = pick.([["a", "e"], ["a", "aa"], ["az", "bc"], ["9", "12"], ["08", "11"], ["a8", "b1"], ["e", "a"], ["zz", "a"],
                ["A", "c"], ["1", "1"], ["", "b"], ["Zz", "aab"]])
  excl = pick.(["", ", true", ", false"])
  # Spinel は String#upto の break の値を捨てて受け手を返す（--cruby-only でだけ作る。reports/2026-12-13-str-upto-break-value.md）
  stop = cruby_only ? brk.("v") : ""
  "x = +#{b.inspect}\nk = 0\nr = x.upto(#{e.inspect}#{excl}) { |v| #{stop}print v, \" \" }\nputs\np r"
end

value_case = lambda do
  s = pick_str.call
  lit = s.inspect
  case rng.rand(5)
  when 0 then "p(#{lit}.dump)"
  when 1
    # Spinel の引数なしの encode は受け手そのものを返す（--cruby-only でだけ作る。reports/2026-12-13-str-encode-self.md）
    f = pick.(cruby_only ? %w[encode scrub dedup] : %w[scrub dedup])
    "y = +#{lit}\nz = y.#{f}\ny << \"!\"\np z\np y"
  when 2 then "p(#{lit}.valid_encoding?)\np(#{lit}.scrub(\"?\"))\np(#{lit}.encode(\"UTF-8\"))"
  else
    a = pick_str.call.inspect
    if rng.rand(2).zero? then "p(#{a}.grapheme_clusters)"
    else "k = 0\np(#{a}.#{pick.(%w[each_grapheme_cluster grapheme_clusters])} { |v| #{brk.("v")}p v })"
    end
  end
end

own_case = lambda do
  s = pick_str.call.inspect
  case rng.rand(3)
  when 0
    as = Array.new(rng.rand(0..3)) { rng.rand(2).zero? ? pick_str.call.inspect : pick.([0, 10, 97, 300, 353, -159, 127]).to_s }
    "x = +#{s}\np x.append_as_bytes(#{as.join(", ")})\np x"
  when 1 then "x = +#{s}\np x.#{pick.(%w[encode! scrub!])}\nx << \"z\"\np x"
  else "x = +#{s}\nk = 0\nr = x.each_grapheme_cluster { |v| #{brk.("v")}x << \"q\" if x.size < 9; p v }\np r\np x"
  end
end

cases = Array.new(count) { pick.([aset_case, aset_case, upto_case, value_case, value_case, own_case]).call }

build = File.join(ROOT, "build", "str_misc_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "str-misc-check: #{label} が違う:\n  期待: #{expected.show[0, 400]}\n  実際: #{actual.show[0, 400]}"
end

prog = cases.map { "begin\n#{_1}\nend\n" }.join
path = File.join(build, cruby_only ? "cruby_only.rb" : "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "str-misc-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300)) unless cruby_only

abort "str-misc-check: 失敗" unless ok
puts "str-misc-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)#{cruby_only ? "" : "、Spinel と意味論(spinel)"} が一致）"
