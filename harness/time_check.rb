# frozen_string_literal: true

# Time（UTC。docs/decisions/2026-12-16-time-utc.md）のランダムな差分テスト。
#
# ランダムな秒・マイクロ秒の `Time.at(s, us).utc` と `Time.utc(年, 月, ...)` に、取り出し・算術・比較・丸め・表示を呼ぶ
# プログラムを作り、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
#
#   harness/time_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 150
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/time_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
rand_time = lambda do
  if rng.rand(3).zero?
    "Time.utc(#{rng.rand(0..9999)}, #{rng.rand(1..12)}, #{rng.rand(1..31)}, #{rng.rand(0..23)}, #{rng.rand(0..59)}, #{rng.rand(0..59)})"
  else
    s = rng.rand(5).zero? ? rng.rand(-5 * 10**10..2 * 10**11) : rng.rand(-10**9..2 * 10**9)
    us = rng.rand(3).zero? ? rng.rand(0..999_999) : 0
    "Time.at(#{s}, #{us}).utc"
  end
end

GETTERS = %w[year mon month day mday hour min sec wday yday usec nsec tv_sec tv_usec tv_nsec subsec to_i to_f utc? gmt? zone
             utc_offset gmt_offset gmtoff dst? isdst sunday? monday? tuesday? wednesday? thursday? friday? saturday?
             to_s inspect ctime asctime iso8601 xmlschema to_a].freeze
cases = Array.new(count) do
  a = rand_time.call
  case rng.rand(8)
  when 0, 1, 2 then "(#{a}).#{GETTERS.sample(random: rng)}"
  when 3 then "(#{a}).#{%w[round floor ceil].sample(random: rng)}(#{rng.rand(0..4)})"
  when 4 then "(#{a}) #{%w[+ -].sample(random: rng)} #{rng.rand(-10**6..10**6)}"
  when 5 then "(#{a}) - (#{rand_time.call})"
  when 6 then "(#{a}) #{%w[< <= > >= == != <=>].sample(random: rng)} (#{rng.rand(2).zero? ? a : rand_time.call})"
  else "(#{a}).#{%w[iso8601 xmlschema].sample(random: rng)}(#{rng.rand(0..9)})"
  end
end
# 意味論が Float を返せない（小数の秒が 2^53 ナノ秒以上の大きさ）ものは対象外なので、それは別の行にして外す

prog = cases.each_with_index.map { |c, i| "puts \"@#{i}\"\np(#{c})\n" }.join
build = File.join(ROOT, "build", "time_check")
FileUtils.mkdir_p(build)

ok = true
n = 0
%w[cruby spinel].each do |mode|
  keep = cases.map { true }
  from = 0
  # 意味論の対象外の行（Float で正確に持てない to_f・-）で止まったら、その行を外して続きからやり直す
  while from < cases.size
    sub = cases[from..].each_with_index.map { |c, i| keep[from + i] ? "puts \"@#{from + i}\"\np(#{c})\n" : "" }.join
    path = File.join(build, "probe-#{mode}.rb")
    File.write(path, sub)
    r = run_lean(JSON.generate(SpinelAst.program(sub, path)), mode, timeout: 600)
    break unless r.exc == "LeanOutOfModel"

    stuck = r.stdout.scan(/^@(\d+)$/).flatten.last
    abort "time-check: 意味論(#{mode}) が最初の行より前で止まった: #{r.show[0, 300]}" unless stuck
    keep[stuck.to_i] = false
    from = stuck.to_i + 1
  end
  cs = cases.select.with_index { |_, i| keep[i] }
  p2 = cs.map { |c| "p(#{c})\n" }.join
  path = File.join(build, "#{mode}.rb")
  File.write(path, p2)
  json = JSON.generate(SpinelAst.program(p2, path))
  expected =
    if mode == "cruby"
      c = run_cruby(path, timeout: 60)
      abort "time-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
      c
    else
      run_spinel(path, build, timeout: 600)
    end
  actual = run_lean(json, mode, timeout: 600)
  unless actual.to_h == expected.to_h
    ok = false
    puts "time-check: 意味論(#{mode}) と #{mode == "cruby" ? "CRuby" : "Spinel"} が違う:\n  期待: #{expected.show[0, 600]}\n  実際: #{actual.show[0, 600]}"
    # 最初の違う行を探す
    e = expected.stdout.lines
    a = actual.stdout.lines
    i = e.zip(a).index { |x, y| x != y }
    puts "  最初の違い（#{i + 1} 行目）: #{cs[i]}: 期待 #{e[i]&.strip} 実際 #{a[i]&.strip}" if i
  end
  n = cs.size
end
abort "time-check: 失敗" unless ok
puts "time-check: ok（#{count} 個の式のうち #{n} 個で一致。残りは意味論の対象外）"
