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
  case rng.rand(21)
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
  when 14, 15
    # 段階9: Float#%（右辺は 0 でない値。0 で割る例外は tests/programs/float_mod_zero.rb で見る）
    b = 2.5 if b.zero?
    m = n.zero? ? 7 : n
    # CRuby と Spinel で符号の合わせ方が違う組（積 y * mod のアンダーフロー。tests/programs/float_mod_underflow.rb）は作らない
    x, y, src = case rng.rand(4)
                when 0, 1 then [a, b, "#{lit(a)} % #{lit(b)}"]
                when 2 then [a, m.to_f, "#{lit(a)} % #{m}"]
                else [m.to_f, b, "#{m} % #{lit(b)}"]
                end
    mod_sign_differs?(x, y) ? "puts #{lit(a)} % 3.0" : "puts #{src}"
  when 16, 17
    # 段階9: Float#round(nd)（1 ≦ nd ≦ 14 と、それを超える桁数がそのまま / 0.0 になる場合）。
    # Spinel は 0 でない値から -0.0 になる結果を 0.0 にする（意味論の対象外）ので、その組は作らない
    x = rng.rand(3).zero? ? a : round_target(rng)
    nd = rng.rand(4).zero? ? rng.rand(15..40) : rng.rand(1..14)
    nd = rng.rand(1..14) unless nd <= 14 || x.zero? || !x.finite? || round_short_circuit?(x, nd)
    x = -x if x.finite? && !x.zero? && x.round(nd).zero? && (1.0 / x.round(nd)).negative?
    "puts #{lit(x)}.round(#{nd})"
  when 18, 19, 20
    # 段階13: Float#floor(nd) / Float#ceil(nd)（1 ≦ nd ≦ 22 と、それを超える桁数がそのまま / 0.0 になる場合）。
    # 桁数は半分ほどリテラルでない式 `(nd + 0)` にする（Spinel は別の経路でコンパイルする）
    m = %w[floor ceil].sample(random: rng)
    x = rng.rand(3).zero? ? a : floor_target(rng)
    nd = rng.rand(4).zero? ? rng.rand(23..40) : rng.rand(1..22)
    nd = rng.rand(1..22) unless nd <= 22 || x.zero? || !x.finite? || floor_short_circuit?(x, nd, m == "ceil")
    "puts #{lit(x)}.#{m}(#{rng.rand(2).zero? ? nd : "(#{nd} + 0)"})"
  else "puts #{n.to_f.to_s} == #{n}"
  end
end

# floor / ceil の境目に近い値（k / 10^d の形と、その前後）
def floor_target(rng)
  d = rng.rand(1..12)
  v = rng.rand(-10**7..10**7).to_f / 10**d
  [v, v.next_float, v.prev_float, rand_float(rng)].sample(random: rng)
end

# nd ≧ 23 でも、CRuby が 10^nd を使う前にそのまま返すか 0.0 を返す場合（0.0 は floor なら正の値、ceil なら負の値だけ）
def floor_short_circuit?(x, nd, ceil)
  _, binexp = Math.frexp(x)
  over = nd >= 17 - (binexp > 0 ? binexp / 4 : -((-binexp) / 3) - 1)
  under = nd < -(binexp > 0 ? binexp / 3 + 1 : -((-binexp) / 4))
  over || (under && (ceil ? x < 0 : x > 0))
end

# Spinel の符号の合わせ方（mod != 0 && (mod < 0) != (y < 0)）が CRuby（y * mod < 0）と違う結果になるか
def mod_sign_differs?(x, y)
  return false if y.nan? || x.nan? || x.infinite?
  r = x.zero? || y.infinite? ? x : (x.to_r - y.to_r * (x.to_r / y.to_r).truncate).to_f  # C の fmod（正確）
  (r != 0 && ((r < 0) != (y < 0))) != (y * r < 0)
end

# round の境目に近い値（x.xx5 の形と、その前後）
def round_target(rng)
  d = rng.rand(1..8)
  base = rng.rand(-10**6..10**6) * 10 + 5
  v = base.to_f / 10**(d + 1)
  [v, v.next_float, v.prev_float, rand_float(rng)].sample(random: rng)
end

# nd ≧ 15 でも、CRuby が有理数の計算に入る前に（桁が精度を超えて）そのまま返すか 0.0 を返す場合
def round_short_circuit?(x, nd)
  _, binexp = Math.frexp(x)
  over = nd >= 17 - (binexp > 0 ? binexp / 4 : -((-binexp) / 3) - 1)
  under = nd < -(binexp > 0 ? binexp / 3 + 1 : -((-binexp) / 4))
  over || under
end

# 段階15: 15 桁以上の round（CRuby は有理数で計算する。docs/decisions/2026-12-01-do-while-round15.md）。
# Spinel は別の計算で CRuby と違う値になることがある（reports/2026-12-01-float-round-15-digits.md）ので、CRuby とだけ比べる。
# 桁が精度を超えない（そのまま返さない）・小さすぎない（0.0 にしない）桁数を選ぶ。指数はふつうの大きさと、非正規化数の近くの両方
def round15_line(rng)
  be = rng.rand(3).zero? ? rng.rand(-1074..-900) : rng.rand(-70..7)
  x = Math.ldexp(1.0 + rng.rand, be)
  x = x.round(rng.rand(1..20)) if rng.rand(3).zero? && x.abs > 1e-300
  x = -x if rng.rand(2).zero?
  bin = Math.frexp(x)[1]
  lo = [15, bin <= 0 ? -bin / 4 : 0].max
  hi = 16 - (bin > 0 ? bin / 4 : -((-bin) / 3) - 1)
  return "puts #{lit(x)}.round(15)" if x.zero? || hi < lo
  "puts #{lit(x)}.round(#{rng.rand(lo..hi)})"
end

# 負の桁数の round・floor・ceil（段階13 で floor・ceil を足した。Spinel は倍精度で計算するので Spinel モードでは対象外。CRuby と意味論の CRuby モードだけを比べる）
def cruby_only_line(rng)
  return round15_line(rng) if rng.rand(2).zero?
  a = rand_float(rng)
  a = rand_float(rng) % 1e30 unless a.finite?
  a = 1.5 unless a.finite?
  "puts #{lit(a)}.#{%w[round floor ceil].sample(random: rng)}(#{-rng.rand(1..25)})"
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
# 負の桁数の round と 15 桁以上の round: CRuby と意味論（CRuby モード）だけ
opts[:files].times do |fi|
  src = File.join(BUILD, "float_neg_round_#{opts[:seed]}_#{fi}.rb")
  n = [opts[:lines] / 4, 1].max
  File.write(src, Array.new(n) { cruby_only_line(rng) }.join("\n") + "\n")
  json = JSON.generate(SpinelAst.program(File.read(src), src))
  base = run_cruby(src)
  got = run_lean(json, "cruby")
  total += n
  if got.to_h == base.to_h
    puts "float-check: PASS #{File.basename(src)} (#{n} lines, CRuby only)"
  else
    failed = true
    puts "float-check: FAIL #{File.basename(src)}: #{got.show[0, 300]}"
  end
end
puts "float-check: #{failed ? 'FAILED' : 'ok'} (#{total} lines, seed #{opts[:seed]})"
exit(failed ? 1 : 0)
