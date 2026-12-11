# frozen_string_literal: true

# Float の問い合わせと割り算の仲間（docs/decisions/2026-12-11-float-queries.md）のランダムな差分テスト。
#
# 0.0・-0.0・無限大・NaN・非正規化数・最大の値を含むランダムな Float で abs・magnitude・zero?・positive?・negative?・
# nonzero?・integer?・finite?・infinite?・nan?・abs2・to_int・next_float・prev_float・fdiv・quo・modulo・div・remainder を
# 呼ぶプログラムを作り、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
# 割り算の仲間の引数は Float か小さい Integer。Integer にする to_int・div は、Spinel モードでは int64 に収まらないと RangeError。
#
#   harness/float_query_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/float_query_check.rb [--seed N] [--count N]"
  end
end

UNARY = %w[abs magnitude zero? positive? negative? nonzero? integer? finite? infinite? nan? abs2 to_int next_float prev_float].freeze
BINARY = %w[fdiv quo modulo div remainder].freeze
INF = Float::INFINITY
SPECIAL = [0.0, -0.0, INF, -INF, Float::NAN, 5.0e-324, -5.0e-324, Float::MAX, -Float::MAX, Float::MIN, -Float::MIN,
           1.0, -1.0, 0.5, 2.5, -2.5, 1.0e20, -1.0e20, 9.223372036854776e18, -9.223372036854776e18].freeze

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
pick_arg = -> { rng.rand(4).zero? ? rng.rand(-3..3) : pick_float.call }

lit = lambda do |x|
  next x.to_s if x.is_a?(Integer)
  next "(0.0 / 0)" if x.nan?
  next(x.positive? ? "(1.0 / 0)" : "(-1.0 / 0)") if x.infinite?
  x.zero? && 1.0 / x < 0 ? "(-0.0)" : "(#{x.inspect})"
end

cases = Array.new(count) do
  if rng.rand(2).zero?
    [UNARY.sample(random: rng), pick_float.call, nil]
  else
    [BINARY.sample(random: rng), pick_float.call, pick_arg.call]
  end
end

RESCUES = %w[ZeroDivisionError FloatDomainError RangeError].freeze
line = lambda do |(f, a, b)|
  call = b.nil? ? "#{lit.call(a)}.#{f}" : "#{lit.call(a)}.#{f}(#{lit.call(b)})"
  "begin\n  p(#{call})\n" + RESCUES.map { |e| "rescue #{e}\n  puts \"#{e}\"\n" }.join + "end\n"
end

build = File.join(ROOT, "build", "float_query_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "float-query-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

prog = cases.map(&line).join
path = File.join(build, "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "float-query-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300))

abort "float-query-check: 失敗" unless ok
puts "float-query-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)、Spinel と意味論(spinel) が一致）"
