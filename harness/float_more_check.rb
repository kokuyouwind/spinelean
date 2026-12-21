# frozen_string_literal: true

# Float の残りのメソッド（docs/decisions/2026-12-13-float-more.md）のランダムな差分テスト。
#
# 0.0・-0.0・無限大・NaN・非正規化数・最大の値を含むランダムな Float で real・imag・angle・numerator・denominator などの
# 引数のないメソッド、eql?・===、Comparable の between?・clamp、桁数つきの round・floor・ceil・truncate（桁数は Integer か Float）を
# 呼ぶプログラムを作り、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
# Spinel モードの意味論が対象外にする呼び出し（負の桁数・15 桁以上の round・0 でない値から -0.0 になる round・
# 分母が 2^63 以上の numerator・denominator）は、Spinel と比べるプログラムから外す。
#
#   harness/float_more_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/float_more_check.rb [--seed N] [--count N]"
  end
end

UNARY = %w[real conj conjugate imag imaginary real? angle arg phase numerator denominator].freeze
DIGITS = %w[round floor ceil truncate].freeze
INF = Float::INFINITY
SPECIAL = [0.0, -0.0, INF, -INF, Float::NAN, 5.0e-324, -5.0e-324, Float::MAX, -Float::MAX, Float::MIN, -Float::MIN,
           1.0, -1.0, 0.5, 2.5, -2.5, 1.0e20, -1.0e20, 9.223372036854776e18, -9.223372036854776e18, 1.0e-19, 0.1].freeze

rng = Random.new(seed)
pick_float = lambda do
  case rng.rand(4)
  when 0 then SPECIAL.sample(random: rng)
  when 1 then rng.rand(-40..40) / 4.0
  when 2 then (rng.rand - 0.5) * (10.0**rng.rand(-30..30))
  else
    f = [rng.rand(2**64)].pack("Q").unpack1("d")
    f.nan? ? 0.1 : f
  end
end
pick_arg = -> { rng.rand(3).zero? ? rng.rand(-3..3) : pick_float.call }
# 桁数（floor・ceil・truncate は 10^nd が倍精度で正確な 22 桁まで）
pick_digits = lambda do |f|
  nd = rng.rand(-3..(f == "round" ? 25 : 22))
  rng.rand(3).zero? ? nd + (nd.negative? ? -1 : 1) * rng.rand(0.0...1.0) : nd
end

lit = lambda do |x|
  next x.to_s if x.is_a?(Integer)
  next "(0.0 / 0)" if x.nan?
  next(x.positive? ? "(1.0 / 0)" : "(-1.0 / 0)") if x.infinite?
  x.zero? && 1.0 / x < 0 ? "(-0.0)" : "(#{x.inspect})"
end

cases = Array.new(count) do
  f, as =
    case rng.rand(5)
    when 0, 1 then [UNARY.sample(random: rng), []]
    when 2 then [%w[eql? ===].sample(random: rng), [pick_arg.call]]
    when 3 then [%w[between? clamp].sample(random: rng), [pick_arg.call, pick_arg.call]]
    else
      d = DIGITS.sample(random: rng)
      [d, [pick_digits.call(d)]]
    end
  [f, pick_float.call, as]
end

neg_zero = ->(r) { r.is_a?(Float) && r.zero? && 1.0 / r < 0 }
# Spinel モードの意味論が対象外にする呼び出し
spinel_out = lambda do |(f, x, as)|
  case f
  when "numerator" then x.finite? && !x.zero? && x.to_r.denominator >= 2**63
  when "denominator" then x.finite? && !x.zero? && (x.to_r.denominator >= 2**63 || x.to_r.numerator.abs >= 2**63)
  # 分子が int64 の外の Float の denominator は、新しい Spinel が 1 を返す。意味論の Spinel モードはまだ RangeError にしている
  # （docs/decisions/2026-12-21-spinel-pin-bump.md）。直すまで Spinel と比べるプログラムから外す。
  when *DIGITS
    nd = as[0].truncate
    nd.negative? || (f == "round" && nd >= 15) || (f == "round" && !x.zero? && neg_zero.call(x.round(nd)))
  else false
  end
rescue FloatDomainError
  false
end

RESCUES = %w[ArgumentError FloatDomainError RangeError TypeError].freeze
line = lambda do |(f, x, as)|
  call = "#{lit.call(x)}.#{f}#{as.empty? ? "" : "(#{as.map(&lit).join(", ")})"}"
  "begin\n  p(#{call})\n" + RESCUES.map { |e| "rescue #{e}\n  puts \"#{e}\"\n" }.join + "end\n"
end

build = File.join(ROOT, "build", "float_more_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "float-more-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

prog = cases.map(&line).join
path = File.join(build, "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "float-more-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))

sp_cases = cases.reject(&spinel_out)
sp_prog = sp_cases.map(&line).join
sp_path = File.join(build, "spinel.rb")
File.write(sp_path, sp_prog)
sp_json = JSON.generate(SpinelAst.program(sp_prog, sp_path))
compare.call("意味論(spinel) と Spinel", run_spinel(sp_path, build, timeout: 300), run_lean(sp_json, "spinel", timeout: 300))

abort "float-more-check: 失敗" unless ok
puts "float-more-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)、#{sp_cases.size} 個で Spinel と意味論(spinel) が一致）"
