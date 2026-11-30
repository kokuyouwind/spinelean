#!/usr/bin/env ruby
# frozen_string_literal: true

# Float の差分テスト（段階6。docs/decisions/2026-11-30-float.md）。
#
# ランダムな倍精度の値と演算を並べた Ruby のプログラムを作り、CRuby・Spinel・意味論（CRuby モード / Spinel モード）で
# 実行して stdout を比べる。意味論の Float#to_s（最短の10進表記、floatToS）・リテラルの丸め（floatLit）・
# 四則演算・Integer との混ざった演算と正確な比較・to_i / floor / ceil / round を、実機と突き合わせるためのもの。
#
#   ruby harness/float_check.rb                 # 既定: シード 1、1 本あたり 400 行 × 3 本
#   ruby harness/float_check.rb --seed 7 --lines 5000 --files 10
#
# 値の作り方（偏りを持たせる）:
#   - ランダムなビット列（非正規化数・巨大な値・NaN・無限大を含む。NaN と無限大はリテラルに書けないので式で作る）
#   - 桁数の少ない10進数、整数値、x.5（round の境目）、10 の累乗の近く（to_s の固定小数点 / 指数表記の境目）
# Integer は int64 の範囲（2^53 を超えるものを含む）。to_i などは結果が int64 に収まる値だけに使う
# （収まらないときは CRuby が多倍長、Spinel が RangeError になる。これは tests/programs/float_*.rb で別に見る）。

require_relative "runners"

opts = { seed: 1, lines: 400, files: 3 }
ARGV.each_slice(2) do |k, v|
  case k
  when "--seed" then opts[:seed] = Integer(v)
  when "--lines" then opts[:lines] = Integer(v)
  when "--files" then opts[:files] = Integer(v)
  else abort "usage: float_check.rb [--seed N] [--lines N] [--files N]"
  end
end

BUILD = File.join(ROOT, "build", "float_check")
FileUtils.mkdir_p(BUILD)
rng = Random.new(opts[:seed])

# 値を Ruby の式として書く（NaN・無限大・-0.0 は式で作る）
def lit(x)
  return "(0.0 / 0.0)" if x.nan?
  return(x.positive? ? "(1.0 / 0.0)" : "(-1.0 / 0.0)") if x.infinite?
  s = x.to_s
  s.start_with?("-") ? "(#{s})" : s
end

def rand_bits_float(rng) = [rng.rand(2**64)].pack("Q>").unpack1("G")

def rand_float(rng)
  case rng.rand(10)
  when 0, 1 then rand_bits_float(rng)
  when 2 then rng.rand(-1000..1000) / 8.0
  when 3 then rng.rand(-10**6..10**6) / 100.0
  when 4 then (rng.rand(-200..200) + 0.5)
  when 5 then 10.0**rng.rand(-20..25) * [1, -1, 3, 0.999999, 1.0000001].sample(random: rng)
  when 6 then rng.rand(-(2**60)..(2**60)).to_f
  when 7 then rng.rand * 10**rng.rand(-6..18)
  when 8 then [0.0, -0.0, 0.1, 0.2, 0.3, 1e15, 1e16, 1e-4, 1e-5, 9007199254740993.0, 5e-324, 1.7976931348623157e308].sample(random: rng)
  else (rng.rand - 0.5) * 2**rng.rand(-1074..1023)
  end
end

def rand_int(rng)
  case rng.rand(4)
  when 0 then rng.rand(-100..100)
  when 1 then rng.rand(-(2**53 + 10)..(2**53 + 10))
  when 2 then [2**53 + 1, -(2**53 + 1), 2**62 + 1, 9223372036854775807, -9223372036854775808].sample(random: rng)
  else rng.rand(-9223372036854775808..9223372036854775807)
  end
end

def int_range?(x) = x.finite? && x.abs < 9.2e18

def line(rng)
  a = rand_float(rng)
  b = rand_float(rng)
  n = rand_int(rng)
  case rng.rand(14)
  when 0 then "puts #{lit(a)}"
  when 1 then "puts #{lit(a)} #{%w[+ - * /].sample(random: rng)} #{lit(b)}"
  when 2 then "puts #{lit(a)} #{%w[< <= > >= == !=].sample(random: rng)} #{lit(b)}"
  when 3 then "puts #{lit(a)} #{%w[+ - * / < <= > >= == !=].sample(random: rng)} #{n}"
  when 4 then "puts #{n} #{%w[+ - * / < <= > >= == !=].sample(random: rng)} #{lit(a)}"
  when 5 then "puts #{n}.to_f"
  when 6, 7
    x = int_range?(a) ? a : rand_float(rng) % 1e6
    x = 0.5 unless int_range?(x)
    "puts #{lit(x)}.#{%w[to_i floor ceil round].sample(random: rng)}"
  when 8 then "puts \"v=\#{#{lit(a)}}\""
  when 9 then "puts #{lit(a)}.to_s"
  when 10 then "puts -#{lit(a)}"
  when 11 then "puts #{lit(a)}.to_f == #{lit(a)}"
  when 12 then "puts((#{lit(a)} + #{lit(b)}) * #{lit(b)} - #{lit(a)} / #{lit(b)})"
  else "puts #{n.to_f.to_s} == #{n}"
  end
end

failed = false
total = 0
opts[:files].times do |fi|
  src = File.join(BUILD, "float_#{opts[:seed]}_#{fi}.rb")
  File.write(src, Array.new(opts[:lines]) { line(rng) }.join("\n") + "\n")
  json = JSON.generate(SpinelAst.program(File.read(src), src))
  results = {
    "cruby" => run_cruby(src),
    "spinel" => run_spinel(src, BUILD),
    "lean(cruby)" => run_lean(json, "cruby"),
    "lean(spinel)" => run_lean(json, "spinel")
  }
  total += opts[:lines]
  base = results["cruby"]
  bad = results.reject { |_, r| r.to_h == base.to_h }
  if bad.empty?
    puts "float-check: PASS #{File.basename(src)} (#{opts[:lines]} lines)"
  else
    failed = true
    puts "float-check: FAIL #{File.basename(src)}"
    lines = File.readlines(src)
    bad.each do |who, r|
      puts "  #{who}: #{r.show[0, 200]}" if r.exc || r.status != base.status
      r.stdout.lines.zip(base.stdout.lines).each_with_index do |(got, want), i|
        next if got == want
        puts "  #{who} line #{i + 1}: #{lines[i]&.strip}  got=#{got.inspect} want=#{want.inspect}"
        break
      end
    end
  end
end
puts "float-check: #{failed ? 'FAILED' : 'ok'} (#{total} lines, seed #{opts[:seed]})"
exit(failed ? 1 : 0)
