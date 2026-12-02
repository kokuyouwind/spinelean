# frozen_string_literal: true

# 実証「暦の往復」（tests/programs/date_jd.rb）の差分テスト。
#
# 1. ランダムな通日と年月日（有効でないものも含む）で jd_to_gregorian・jd_roundtrip・gregorian_to_jd・valid_civil?・
#    civil_roundtrip を呼ぶプログラムを作り、CRuby・Spinel・意味論（CRuby モード / Spinel モード）で実行して比べる。
# 2. 同じ値で、Ruby で書いた版が CRuby の date ライブラリ（C で書かれた本物の Date）と同じかを CRuby で確かめる
#    （Date.jd(jd, Date::GREGORIAN)、Date.civil(y, m, d, Date::GREGORIAN).jd、Date.valid_civil?(y, m, d, Date::GREGORIAN)）。
#    Date は負の月・日を末尾から数えるが、Ruby の版は数えないので、valid_civil? は月と日が正のものだけ比べる。
#    往復（jd_roundtrip(jd) == jd、有効なら civil_roundtrip(y, m, d) == [y, m, d]）もここで確かめる。
#
#   harness/date_jd_check.rb [--seed N] [--count N]

require_relative "runners"
require "date"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/date_jd_check.rb [--seed N] [--count N]"
  end
end

src = File.read(File.join(ROOT, "tests", "programs", "date_jd.rb"), encoding: "UTF-8")
defs = src[/^def gregorian_leap\?.*?(?=^puts )/m] or abort "date_jd.rb にメソッドの定義が見つかりません"

rng = Random.new(seed)
# Spinel モードの定理の前提（|jd| ≤ 10^15、|y| ≤ 10^12）の中から選ぶ
rand_jd = lambda do
  case rng.rand(5)
  when 0 then rng.rand(2_299_161 - 1000..2_299_161 + 1000) # 改暦のころ
  when 1 then rng.rand(2_400_000..2_500_000) # 1858〜2132 年
  when 2 then rng.rand(-2_000_000..0) # 紀元前
  when 3 then [0, -1, 1, -32_045, -32_044, 10**15, -(10**15), 1_721_426].sample(random: rng)
  else rng.rand(-(10**15)..10**15)
  end
end
rand_year = lambda do
  case rng.rand(4)
  when 0 then [1600, 1700, 1900, 2000, 2100, 2400, 0, -1, -100, -400, -4713, 4800, -4800].sample(random: rng)
  when 1 then rng.rand(-5000..5000)
  when 2 then rng.rand(1500..2500)
  else rng.rand(-(10**12)..10**12)
  end
end
rand_ymd = lambda do
  y = rand_year.call
  if rng.rand(3).zero?
    [y, rng.rand(-1..14), rng.rand(-1..33)] # 有効でないものを多めに
  else
    m = rng.rand(1..12)
    [y, m, [rng.rand(1..28), 29, 30, 31].sample(random: rng)]
  end
end
cases = Array.new(count) { [rand_jd.call, rand_ymd.call] }

build = File.join(ROOT, "build", "date_jd_check")
FileUtils.mkdir_p(build)

# 1. CRuby・Spinel・意味論
prog1 = defs + cases.map { |jd, (y, m, d)|
  "p jd_to_gregorian(#{jd})\nputs jd_roundtrip(#{jd})\nputs gregorian_to_jd(#{y}, #{m}, #{d})\n" \
    "puts valid_civil?(#{y}, #{m}, #{d})\np civil_roundtrip(#{y}, #{m}, #{d})\n"
}.join
f1 = File.join(build, "date_jd_semantics.rb")
File.write(f1, prog1)
c = run_cruby(f1, timeout: 60)
abort "date-jd-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
sp = run_spinel(f1, build, timeout: 120)
json = JSON.generate(SpinelAst.program(prog1, f1))
lc = run_lean(json, "cruby", timeout: 300)
ls = run_lean(json, "spinel", timeout: 300)
ok = true
[["Spinel", sp], ["意味論(cruby)", lc], ["意味論(spinel)", ls]].each do |name, r|
  next if r.to_h == c.to_h
  ok = false
  puts "date-jd-check: #{name} が CRuby と違う: #{r.show[0, 300]}"
end

# 2. CRuby の date ライブラリとの比較と、往復
checks = cases.flat_map { |jd, (y, m, d)|
  cs = [
    "Date.jd(#{jd}, Date::GREGORIAN).then { |t| [t.year, t.mon, t.mday] } == jd_to_gregorian(#{jd})",
    "jd_roundtrip(#{jd}) == #{jd}"
  ]
  if m >= 1 && d >= 1
    cs << "Date.valid_civil?(#{y}, #{m}, #{d}, Date::GREGORIAN) == valid_civil?(#{y}, #{m}, #{d})"
  end
  if m >= 1 && m <= 12 && d >= 1 && Date.valid_civil?(y, m, d, Date::GREGORIAN)
    cs << "Date.civil(#{y}, #{m}, #{d}, Date::GREGORIAN).jd == gregorian_to_jd(#{y}, #{m}, #{d})"
    cs << "civil_roundtrip(#{y}, #{m}, #{d}) == [#{y}, #{m}, #{d}]"
  end
  cs
}
prog2 = "require \"date\"\n" + defs + checks.map { |e| "puts(#{e})\n" }.join
f2 = File.join(build, "date_jd_library.rb")
File.write(f2, prog2)
r2 = run_cruby(f2, timeout: 60)
if r2.stdout != "true\n" * checks.size || !r2.status.zero?
  ok = false
  bad = r2.stdout.lines.each_with_index.reject { |l, _| l == "true\n" }.first(3).map { |_, i| checks[i] }
  puts "date-jd-check: CRuby の Date と違う: #{bad.inspect} #{r2.show[0, 200]}"
end

abort "date-jd-check: 失敗" unless ok
puts "date-jd-check: ok（#{count} 組。CRuby・Spinel・意味論が一致し、CRuby の Date と #{checks.size} 個の比較が一致）"
