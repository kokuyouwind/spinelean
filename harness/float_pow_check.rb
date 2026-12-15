# frozen_string_literal: true

# Float の累乗（docs/decisions/2026-12-15-float-pow.md）のランダムな差分テスト。
#
# 0.0・-0.0・無限大・NaN・非正規化数・最大の値を含むランダムな Float と Integer で `x ** y`（x が Float か Integer、
# y が Float か Integer）と `n.pow(y)`（y が Float）を呼ぶプログラムを作り、CRuby と意味論（CRuby モード）、
# Spinel と意味論（Spinel モード）を比べる。
#
# 意味論は C の `pow` の値を「正しく丸めた値。ただし丸めの境目から 3/64 ULP より近ければ対象外」と定めるので、
# 先に意味論でそれぞれの呼び出しを評価し、対象外の呼び出しを外したプログラムで比べる。外した数も表示する
# （ランダムな値では数 % ほど）。Spinel と比べるプログラムからは、Spinel モードの意味論が対象外にする呼び出し
# （負の底と整数でない指数。Spinel は静的な型によって Math::DomainError か NaN になる）も外す。
#
#   harness/float_pow_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 300
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/float_pow_check.rb [--seed N] [--count N]"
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
pick_exp = -> { rng.rand(3).zero? ? pick_int.call : (rng.rand(2).zero? ? rng.rand(-30..30).to_f : pick_float.call) }

lit = lambda do |x|
  next "(#{x})" if x.is_a?(Integer)
  next "(0.0 / 0)" if x.nan?
  next(x.positive? ? "(1.0 / 0)" : "(-1.0 / 0)") if x.infinite?
  x.zero? && 1.0 / x < 0 ? "(-0.0)" : "(#{x.inspect})"
end

cases = Array.new(count) do
  case rng.rand(4)
  when 0, 1 then [pick_float.call, "**", pick_exp.call]
  when 2 then [pick_int.call, "**", pick_float.call]
  else [pick_int.call, "pow", pick_float.call]
  end
end

RESCUES = %w[TypeError ZeroDivisionError].freeze
call = ->((x, f, y)) { f == "**" ? "#{lit.call(x)} ** #{lit.call(y)}" : "#{lit.call(x)}.pow(#{lit.call(y)})" }
line = lambda do |c|
  "begin\n  p(#{call.call(c)})\n" + RESCUES.map { |e| "rescue #{e}\n  puts \"#{e}\"\n" }.join + "end\n"
end

build = File.join(ROOT, "build", "float_pow_check")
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
    abort "float-pow-check: 意味論(#{mode}) が最初の行より前で止まった: #{r.show[0, 300]}" unless stuck
    keep[stuck.to_i] = false
    from = stuck.to_i + 1
  end
  keep
end

ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "float-pow-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

run_mode = lambda do |mode|
  keep = in_model.call(mode)
  cs = cases.select.with_index { |_, i| keep[i] }
  prog = cs.map(&line).join
  path = File.join(build, "#{mode}.rb")
  File.write(path, prog)
  json = JSON.generate(SpinelAst.program(prog, path))
  expected =
    if mode == "cruby"
      c = run_cruby(path, timeout: 60)
      abort "float-pow-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
      c
    else
      run_spinel(path, build, timeout: 300)
    end
  compare.call("意味論(#{mode}) と #{mode == "cruby" ? "CRuby" : "Spinel"}", expected, run_lean(json, mode, timeout: 300))
  cs.size
end

n_cruby = run_mode.call("cruby")
n_spinel = run_mode.call("spinel")
abort "float-pow-check: 失敗" unless ok
puts "float-pow-check: ok（#{count} 個の呼び出しのうち #{n_cruby} 個で CRuby と意味論(cruby)、" \
     "#{n_spinel} 個で Spinel と意味論(spinel) が一致。残りは意味論の対象外）"
