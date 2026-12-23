# frozen_string_literal: true

# Complex の abs・arg・polar と、Float を部分にする Complex、Float の to_r・rationalize、Rational の Float の指数
# （docs/decisions/2026-12-16-complex-polar-float-rat.md）のランダムな差分テスト。
#
# Integer・Rational・Float（0.0・-0.0 を含む）を部分にする Complex と実数を作り、`abs`・`arg`・`polar`・`abs2`・
# `+ - * / quo fdiv`・`**`（Integer）・`coerce`・`to_s`・`inspect`・`==`、`Float#to_r`・`rationalize`・`to_c`・`i`、
# `Rational ** Float` を呼ぶプログラムを作り、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
#
# `**` は Integer・Float・Rational・Complex の指数（docs/decisions/2026-12-22-complex-pow-arg.md）。Spinel モードで CRuby と手順の違う
# 所（Float の部分の Integer の累乗）も、Spinel と意味論(spinel) を比べて確かめる。
#
# `abs`・`arg` は C の `hypot`・`atan2` の値を「正しく丸めた値。ただし丸めの境目から 1/8 ULP（`atan2` は 1/16 ULP）より近ければ対象外」と定めるので、
# 先に意味論でそれぞれの呼び出しを評価し、対象外の呼び出しを外したプログラムで比べる（外した数も表示する）。
# Spinel は 1 つのプログラムにまとめてコンパイルできないときがあるので、Spinel と比べるのは 1 行ずつ。
#
#   harness/complex_more_check.rb [--seed N] [--count N] [--spinel-count N]

require_relative "runners"

seed = 1
count = 300
spinel_count = 40
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--spinel-count" then spinel_count = Integer(args.shift)
  else abort "usage: harness/complex_more_check.rb [--seed N] [--count N] [--spinel-count N]"
  end
end

rng = Random.new(seed)
pick_int = -> { rng.rand(5).zero? ? rng.rand(-2**40..2**40) : rng.rand(-12..12) }
pick_rat = -> { Rational(rng.rand(-30..30), rng.rand(1..12)) }
pick_flt = lambda do
  case rng.rand(5)
  when 0 then rng.rand(-40..40) / 4.0
  when 1 then (rng.rand - 0.5) * (10.0**rng.rand(-8..8))
  when 2 then rng.rand(-100..100) / 10.0
  when 3 then [0.0, -0.0, 1.5, -0.25, 0.1, 3.0, 1.0e-5, 123_456.789, 2.0**60].sample(random: rng)
  else rng.rand * 4
  end
end
pick_real = -> { [pick_int, pick_int, pick_rat, pick_flt, pick_flt].sample(random: rng).call }

lit = lambda do |x|
  case x
  when Integer then "(#{x})"
  when Rational then "Rational(#{x.numerator}, #{x.denominator})"
  else x.zero? && 1.0 / x < 0 ? "(-0.0)" : "(#{x.inspect})"
  end
end
pick_cpx = lambda do
  case rng.rand(6)
  when 0 then "Complex(#{lit.call(pick_int.call)}, #{lit.call(pick_int.call)})"
  when 1 then "Complex(#{lit.call(pick_flt.call)}, #{lit.call(pick_flt.call)})"
  when 2 then "Complex(#{lit.call(pick_rat.call)}, #{lit.call(pick_rat.call)})"
  else "Complex(#{lit.call(pick_real.call)}, #{lit.call(pick_real.call)})"
  end
end
pick_num = -> { rng.rand(3).zero? ? lit.call(pick_real.call) : pick_cpx.call }

UNARY = %w[abs magnitude arg angle phase polar abs2 conj -@ to_s inspect real imag rect finite? zero?].freeze
BIN = %w[+ - * / ==].freeze

cases = Array.new(count) do
  case rng.rand(10)
  when 0, 1 then "#{pick_cpx.call}.#{UNARY.sample(random: rng)}".sub(".-@", ".-@()")
  when 2, 3, 4 then "(#{pick_num.call} #{BIN.sample(random: rng)} #{pick_num.call})"
  when 5 then "#{pick_cpx.call}.#{%w[quo fdiv].sample(random: rng)}(#{pick_num.call})"
  when 6
    x = pick_cpx.call
    # 角が π/4 の倍数（近道の手順）も混ぜる
    x = [lit.call(pick_flt.call), lit.call(pick_int.call)].sample(random: rng).then { |v| "Complex(#{v}, #{["", "-"].sample(random: rng)}#{v})" } if rng.rand(4).zero?
    w = case rng.rand(5)
        when 0, 1 then rng.rand(-5..6).to_s
        when 2 then lit.call(rng.rand(-12..12) / 4.0)
        when 3 then lit.call(Rational(rng.rand(-6..6), rng.rand(1..4)))
        else "Complex(#{lit.call(rng.rand(-3..3))}, #{lit.call([0, 1, -2, 0.5, -1.25].sample(random: rng))})"
        end
    "(#{x} ** #{w})"
  when 7 then "#{pick_cpx.call}.coerce(#{pick_num.call})"
  when 8
    x = lit.call(pick_flt.call)
    ["#{x}.to_r", "#{x}.rationalize", "#{x}.to_c", "#{x}.i", "#{lit.call(pick_rat.call)} ** #{lit.call([pick_flt, pick_rat].sample(random: rng).call)}"]
      .sample(random: rng)
  else "#{pick_cpx.call}.#{%w[to_c to_s inspect].sample(random: rng)}"
  end
end

RESCUES = %w[ZeroDivisionError RangeError FloatDomainError TypeError ArgumentError].freeze
line = lambda do |expr|
  "begin\n  p(#{expr})\n" + RESCUES.map { |e| "rescue #{e}\n  puts \"#{e}\"\n" }.join + "end\n"
end

build = File.join(ROOT, "build", "complex_more_check")
FileUtils.mkdir_p(build)

# 意味論で評価して、対象外になる呼び出しを見つける。対象外の呼び出しで評価が止まるので、各行の前に印を出し、
# 止まった行を外して続きからやり直す
in_model = lambda do |mode, exprs|
  keep = exprs.map { true }
  from = 0
  while from < exprs.size
    prog = exprs[from..].each_with_index.map { |c, i| "puts \"@#{from + i}\"\n#{line.call(c)}" }.join
    path = File.join(build, "probe-#{mode}.rb")
    File.write(path, prog)
    r = run_lean(JSON.generate(SpinelAst.program(prog, path)), mode, timeout: 600)
    break unless r.exc == "LeanOutOfModel"

    stuck = r.stdout.scan(/^@(\d+)$/).flatten.last
    abort "complex-more-check: 意味論(#{mode}) が最初の行より前で止まった: #{r.show[0, 300]}" unless stuck
    keep[stuck.to_i] = false
    from = stuck.to_i + 1
  end
  keep
end

ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "complex-more-check: #{label} が違う:\n  期待: #{expected.show[0, 400]}\n  実際: #{actual.show[0, 400]}"
end

keep = in_model.call("cruby", cases)
cs = cases.select.with_index { |_, i| keep[i] }
prog = cs.map(&line).join
path = File.join(build, "cruby.rb")
File.write(path, prog)
c = run_cruby(path, timeout: 120)
abort "complex-more-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(JSON.generate(SpinelAst.program(prog, path)), "cruby", timeout: 600))

# Spinel は 1 行ずつ（Spinel が断る・コンパイルできない行は数えない）
sp_cases = cases.first(spinel_count)
sp_keep = in_model.call("spinel", sp_cases)
n_spinel = 0
sp_cases.each_with_index do |expr, i|
  next unless sp_keep[i]
  src = line.call(expr)
  spath = File.join(build, "spinel-#{i}.rb")
  File.write(spath, src)
  s = run_spinel(spath, build, timeout: 300)
  next if s.exc && s.exc.to_s.match?(/refus|compile|Compile/i)
  n_spinel += 1
  compare.call("意味論(spinel) と Spinel（#{expr}）", s, run_lean(JSON.generate(SpinelAst.program(src, spath)), "spinel", timeout: 300))
end
abort "complex-more-check: 失敗" unless ok
puts "complex-more-check: ok（#{count} 個の式のうち #{cs.size} 個で CRuby と意味論(cruby)、" \
     "#{n_spinel} 個で Spinel と意味論(spinel) が一致。残りは意味論の対象外）"
