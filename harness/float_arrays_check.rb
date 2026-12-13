# frozen_string_literal: true

# Float の配列を返すメソッドと Integer の rect・polar（docs/decisions/2026-12-13-float-arrays.md）のランダムな差分テスト。
#
# 0.0・-0.0・無限大・NaN・非正規化数・最大の値を含むランダムな Float で divmod・coerce・rect・rectangular・polar を、
# int64 の端を含むランダムな Integer で rect・rectangular・polar を呼ぶプログラムを作り、
# CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
# Spinel モードの意味論は、あふれの RangeError を rescue するのを対象外にする（Spinel は変数を Bignum に昇格させることがある）ので、
# 商が int64 に収まらない divmod と Integer::MIN の polar は Spinel と比べるプログラムから外し、代わりに rescue のない1行のプログラムで比べる。
# 有限の受け手の divmod の商が無限大にあふれる呼び出しも、Spinel と比べるプログラムから外す（下の overflow）。
#
#   harness/float_arrays_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/float_arrays_check.rb [--seed N] [--count N]"
  end
end

MAX = 9_223_372_036_854_775_807
MIN = -MAX - 1
INF = Float::INFINITY
SPECIAL = [0.0, -0.0, INF, -INF, Float::NAN, 5.0e-324, -5.0e-324, Float::MAX, -Float::MAX, Float::MIN, -Float::MIN,
           1.0, -1.0, 0.5, 2.5, -2.5, 1.0e20, -1.0e20, 9.223372036854776e18, -9.223372036854776e18, 1.0e-19, 0.1].freeze
RECT = %w[rect rectangular polar].freeze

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
pick_int = lambda do
  case rng.rand(3)
  when 0 then [MIN, MAX, MIN + 1, 0, 1, -1, 2**53, -2**53].sample(random: rng)
  when 1 then rng.rand(-10..10)
  else rng.rand(MIN..MAX)
  end
end
pick_num = -> { rng.rand(3).zero? ? pick_int.call : pick_float.call }

lit = lambda do |x|
  next x if x.is_a?(String)
  next(x == MIN ? "(#{MIN + 1} - 1)" : "(#{x})") if x.is_a?(Integer)
  next "(0.0 / 0)" if x.nan?
  next(x.positive? ? "(1.0 / 0)" : "(-1.0 / 0)") if x.infinite?
  x.zero? && 1.0 / x < 0 ? "(-0.0)" : "(#{x.inspect})"
end

# [メソッド, 受け手, 引数]
cases = Array.new(count) do
  case rng.rand(6)
  when 0, 1 then ["divmod", pick_float.call, [rng.rand(8).zero? ? %w[nil "a"].sample(random: rng) : pick_num.call]]
  when 2 then ["coerce", pick_float.call, [rng.rand(5).zero? ? %w[nil true false].sample(random: rng) : pick_num.call]]
  when 3, 4 then [RECT.sample(random: rng), pick_float.call, []]
  else [RECT.sample(random: rng), pick_int.call, []]
  end
end

RESCUES = %w[ZeroDivisionError FloatDomainError RangeError TypeError].freeze
line = lambda do |(f, x, as)|
  call = "#{lit.call(x)}.#{f}#{as.empty? ? "" : "(#{as.map(&lit).join(", ")})"}"
  "begin\n  p(#{call})\n" + RESCUES.map { |e| "rescue #{e}\n  puts \"#{e}\"\n" }.join + "end\n"
end

build = File.join(ROOT, "build", "float_arrays_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "float-arrays-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

prog = cases.map(&line).join
path = File.join(build, "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "float-arrays-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))

# 商か絶対値が int64 に収まらない呼び出し。
# 有限の受け手の divmod で商が無限大にあふれると、Spinel は FloatDomainError でなく RangeError を出すので外す
# （Artifact「Spinel バグ報告の下書き」の reports/2026-12-13-float-divmod-inf-range-error.md）
overflow = lambda do |(f, x, as)|
  # NaN・無限大の受け手を 0 で divmod すると、Spinel は ZeroDivisionError でなく FloatDomainError を出す
  # （reports/2026-12-13-float-divmod-zero-check-order.md）
  next true if f == "divmod" && x.is_a?(Float) && !x.finite? && as[0].is_a?(Numeric) && as[0].zero?
  r = x.public_send(f, *as.map { |a| a.is_a?(String) ? nil : a })
  Array(r).any? { |v| v.is_a?(Integer) && !(MIN..MAX).cover?(v) }
rescue FloatDomainError => e
  x.finite? && e.message.include?("Infinity")
rescue StandardError
  false
end
sp_cases = cases.reject(&overflow)
sp_prog = sp_cases.map(&line).join
sp_path = File.join(build, "spinel.rb")
File.write(sp_path, sp_prog)
sp_json = JSON.generate(SpinelAst.program(sp_prog, sp_path))
compare.call("意味論(spinel) と Spinel", run_spinel(sp_path, build, timeout: 300), run_lean(sp_json, "spinel", timeout: 300))

# あふれ: rescue のない1行のプログラムで、Spinel と意味論(spinel) がどちらも RangeError で止まる
OVERFLOWS = ["p(1.0e20.divmod(1))", "p((-1.0e20).divmod(3.0))", "p((#{MIN + 1} - 1).polar)"].freeze
OVERFLOWS.each_with_index do |src, i|
  src += "\n"
  opath = File.join(build, "overflow#{i}.rb")
  File.write(opath, src)
  sp = run_spinel(opath, build, timeout: 120)
  compare.call("あふれ #{src.strip}（意味論(spinel) と Spinel）", sp, run_lean(JSON.generate(SpinelAst.program(src, opath)), "spinel", timeout: 120))
  unless sp.exc == "RangeError"
    ok = false
    puts "float-arrays-check: あふれ #{src.strip} で Spinel が RangeError にならなかった: #{sp.show[0, 300]}"
  end
end

abort "float-arrays-check: 失敗" unless ok
puts "float-arrays-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)、#{sp_cases.size} 個と #{OVERFLOWS.size} 個のあふれで Spinel と意味論(spinel) が一致）"
