# frozen_string_literal: true

# Math の sin・cos・ldexp・frexp・引数2つの log と定数（docs/decisions/2026-12-15-math-module.md）と
# tan・atan・asin・acos（docs/decisions/2026-12-21-math-tan-atan-asin-acos.md）と、双曲線関数・cbrt・log10・log1p・expm1・
# erf・erfc・gamma・lgamma（docs/decisions/2026-12-22-math-libm-rest.md）のランダムな差分テスト。
# sqrt・exp・log・log2 は harness/math_check.rb。
#
# 0.0・-0.0・無限大・NaN・非正規化数・最大の値を含むランダムな Float と Integer（と、TypeError になる nil・String・true）で
# 上の関数と `Math::PI`・`Math::E` を使うプログラムを作り、
# CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
#
# 意味論は値を「正しく丸めた値。ただし libm がその値を返すと言えなければ対象外」と定めるので、
# 先に意味論でそれぞれの呼び出しを評価し、対象外の呼び出しを外したプログラムで比べる。外した数も表示する。
# Spinel と比べるプログラムからは、引数2つの log（Spinel は log(x) / log(b) で、CRuby の log2(x) / log2(b) と丸めが違う）と、
# int に収まらない ldexp の指数（Spinel は RangeError にしない）、13 以上の整数の gamma（Spinel は階乗ちょうどにならない）、
# TypeError になる引数を外す（tests/programs/math_spinel_bugs.rb・math_gamma_spinel_bugs.rb。
# spinel-bug: reports/2026-12-15-math-log-base-ldexp.md・reports/2026-12-22-math-gamma-fact-table.md）。
#
#   harness/math_more_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 300
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/math_more_check.rb [--seed N] [--count N]"
  end
end

INF = Float::INFINITY
SPECIAL = [0.0, -0.0, INF, -INF, Float::NAN, 5.0e-324, -5.0e-324, Float::MAX, -Float::MAX, Float::MIN,
           1.0, -1.0, 0.5, -0.5, 2.0, -2.0, 2.5, -2.5, 3.0, 10.0, 0.1, 1.0000000000000002, 0.9999999999999999,
           1.0e-300, 1.0e300, 9.3e18, -9.3e18].freeze

rng = Random.new(seed)
pick_float = lambda do
  case rng.rand(5)
  when 0 then SPECIAL.sample(random: rng)
  when 1 then rng.rand(-40..40) / 4.0
  when 2 then (rng.rand - 0.5) * (10.0**rng.rand(-30..30))
  when 3 then rng.rand * 4
  else
    f = [rng.rand(2**64)].pack("Q").unpack1("d")
    f.nan? ? 0.1 : f
  end
end
pick_int = -> { rng.rand(4).zero? ? rng.rand(-2**40..2**40) : rng.rand(-30..30) }
pick_num = -> { rng.rand(4).zero? ? pick_int.call : pick_float.call }
BAD = %w[nil "a" true].freeze
pick_arg = -> { rng.rand(20).zero? ? BAD.sample(random: rng) : pick_num.call }
pick_ldexp_n = lambda do
  case rng.rand(6)
  when 0 then rng.rand(-1100..1100)
  when 1 then rng.rand(-1100..1100) + rng.rand.round(2)
  when 2 then [2**31, -(2**31) - 1, 2**31 - 1, -(2**31)].sample(random: rng)
  else rng.rand(-60..60)
  end
end

lit = lambda do |x|
  next x if x.is_a?(String)
  next "(#{x})" if x.is_a?(Integer)
  next "(0.0 / 0)" if x.nan?
  next(x.positive? ? "(1.0 / 0)" : "(-1.0 / 0)") if x.infinite?
  x.zero? && 1.0 / x < 0 ? "(-0.0)" : "(#{x.inspect})"
end

FUNCS = %w[sin cos tan atan asin acos sinh cosh tanh asinh acosh atanh cbrt log10 log1p expm1 erf erfc gamma lgamma].freeze
# asin・acos・atanh は定義域の [-1, 1] の中を多めに試す
UNIT = %w[asin acos atanh].freeze
cases = Array.new(count) do
  case rng.rand(12)
  when 0 then ["log", pick_arg.call, pick_arg.call]
  when 1 then ["ldexp", pick_arg.call, rng.rand(15).zero? ? BAD.sample(random: rng) : pick_ldexp_n.call]
  when 2 then ["frexp", pick_arg.call]
  when 3 then ["const", %w[PI E].sample(random: rng), pick_num.call]
  else
    f = FUNCS.sample(random: rng)
    x =
      if UNIT.include?(f) && rng.rand(3).positive? then rng.rand(-1.0..1.0) * 10.0**-rng.rand(0..12)
      elsif f == "gamma" && rng.rand(3).positive? then rng.rand(-2..26)
      else pick_arg.call
      end
    [f, x]
  end
end

RESCUES = %w[TypeError RangeError Math::DomainError].freeze
call = lambda do |(f, *xs)|
  case f
  when "const" then "Math::#{xs[0]} * #{lit.call(xs[1])}"
  when "frexp", "lgamma" then "(x = #{lit.call(xs[0])}; Math.#{f}(x))"
  else "Math.#{f}(#{xs.map(&lit).join(", ")})"
  end
end
line = lambda do |c|
  "begin\n  p(#{call.call(c)})\n" + RESCUES.map { |e| "rescue #{e}\n  puts \"#{e}\"\n" }.join + "end\n"
end
spinel_ok = lambda do |(f, *xs)|
  next false if f == "log" && xs.size == 2
  next false if f == "ldexp" && xs[1].is_a?(Integer) && !(-(2**31)...2**31).cover?(xs[1])
  next false if f == "gamma" && xs[0].is_a?(Numeric) && xs[0] >= 13 && xs[0] <= 23
  xs.none? { |x| x.is_a?(String) }
end

build = File.join(ROOT, "build", "math_more_check")
FileUtils.mkdir_p(build)

# 意味論で評価して、対象外になる呼び出しを見つける。対象外の呼び出しで評価が止まるので、各行の前に印を出し、
# 止まった行を外して続きからやり直す
in_model = lambda do |mode|
  keep = cases.map { true }
  from = 0
  while from < cases.size
    prog = cases[from..].each_with_index.map { |c, i| "puts \"@#{from + i}\"\n#{line.call(c)}" }.join
    path = File.join(build, "probe-#{mode}.rb")
    File.write(path, prog)
    r = run_lean(JSON.generate(SpinelAst.program(prog, path)), mode, timeout: 300)
    break unless r.exc == "LeanOutOfModel"

    stuck = r.stdout.scan(/^@(\d+)$/).flatten.last
    abort "math-more-check: 意味論(#{mode}) が最初の行より前で止まった: #{r.show[0, 300]}" unless stuck
    keep[stuck.to_i] = false
    from = stuck.to_i + 1
  end
  keep
end

ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "math-more-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

run_mode = lambda do |mode|
  keep = in_model.call(mode)
  cs = cases.select.with_index { |c, i| keep[i] && (mode == "cruby" || spinel_ok.call(c)) }
  prog = cs.map(&line).join
  path = File.join(build, "#{mode}.rb")
  File.write(path, prog)
  json = JSON.generate(SpinelAst.program(prog, path))
  expected =
    if mode == "cruby"
      c = run_cruby(path, timeout: 60)
      abort "math-more-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
      c
    else
      run_spinel(path, build, timeout: 300)
    end
  compare.call("意味論(#{mode}) と #{mode == "cruby" ? "CRuby" : "Spinel"}", expected, run_lean(json, mode, timeout: 300))
  cs.size
end

n_cruby, n_spinel = %w[cruby spinel].map { |mode| Thread.new { run_mode.call(mode) } }.map(&:value)
abort "math-more-check: 失敗" unless ok
puts "math-more-check: ok（#{count} 個の呼び出しのうち #{n_cruby} 個で CRuby と意味論(cruby)、" \
     "#{n_spinel} 個で Spinel と意味論(spinel) が一致。残りは意味論の対象外）"
