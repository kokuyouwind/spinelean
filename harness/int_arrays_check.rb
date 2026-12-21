# frozen_string_literal: true

# Integer の配列を返すメソッドと gcd・lcm（docs/decisions/2026-12-13-int-arrays.md）のランダムな差分テスト。
#
# int64 の端を含むランダムな Integer で digits・divmod・coerce・gcd・lcm・gcdlcm を呼ぶプログラムを作り、
# CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
# Spinel モードの意味論は、あふれの RangeError を rescue するのを対象外にする（Spinel は変数を Bignum に昇格させることがある）ので、
# 途中か結果が int64 に収まらない呼び出しは Spinel と比べるプログラムから外し、代わりに rescue のない1行のプログラムで比べる。
#
#   harness/int_arrays_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/int_arrays_check.rb [--seed N] [--count N]"
  end
end

MAX = 9_223_372_036_854_775_807
MIN = -MAX - 1
FLOATS = ["2.5", "-0.5", "0.1", "7.0", "-3.0", "0.0", "-0.0", "1.0e3", "1.0e-300", "(1.0 / 0)", "(-1.0 / 0)",
          "(0.0 / 0)"].freeze

rng = Random.new(seed)
pick = lambda do
  case rng.rand(4)
  when 0 then [MIN, MAX, MIN + 1, MAX - 1, 0, 1, -1, 2**53, -2**53, 2**62, -2**62 - 1].sample(random: rng)
  when 1 then rng.rand(-10..10)
  when 2 then rng.rand(-1000..1000)
  else rng.rand(MIN..MAX)
  end
end
small = -> { rng.rand(4).zero? ? pick.call : rng.rand(-12..12) }
lit = ->(n) { n.is_a?(String) ? n : (n == MIN ? "(#{MIN + 1} - 1)" : n.to_s) }
num = -> { rng.rand(3).zero? ? FLOATS.sample(random: rng) : small.call }

# [式の文字列, 受け手, メソッド, 引数（Integer か Float の式の文字列か nil）]
cases = Array.new(count) do
  x = pick.call
  f, as =
    case rng.rand(8)
    when 0 then ["digits", rng.rand(3).zero? ? [] : [rng.rand(4).zero? ? pick.call : rng.rand(-3..40)]]
    when 1, 2 then ["divmod", [num.call]]
    when 3 then ["coerce", [rng.rand(5).zero? ? "nil" : num.call]]
    else [%w[gcd lcm gcdlcm].sample(random: rng), [rng.rand(6).zero? ? FLOATS.sample(random: rng) : pick.call]]
    end
  x = [x.abs, MAX].min if f == "digits" && rng.rand(4).positive?
  call = "#{lit.call(x)}.#{f}#{as.empty? ? "" : "(#{as.map(&lit).join(", ")})"}"
  [call, x, f, as]
end

line = lambda do |(call, *)|
  "begin\n  p(#{call})\n" + %w[ZeroDivisionError FloatDomainError RangeError ArgumentError TypeError StandardError]
    .map { |k| "rescue #{k}\n  puts \"#{k}\"\n" }.join + "end\n"
end

build = File.join(ROOT, "build", "int_arrays_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "int-arrays-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

prog = cases.map(&line).join
path = File.join(build, "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "int-arrays-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))

# 途中か結果が int64 に収まらない呼び出し（gcd・lcm は絶対値を作るので MIN も外す）。
# NaN・無限大を Integer にする divmod は、Spinel が FloatDomainError でなく RangeError を出すので外す
# （Artifact「Spinel バグ報告の下書き」の reports/2026-12-13-int-divmod-nan-range-error.md）
arg = ->(a) { a.is_a?(String) ? eval(a) : a } # rubocop:disable Security/Eval
overflow = lambda do |(_, x, f, as)|
  next true if %w[gcd lcm gcdlcm].include?(f) && (x == MIN || as[0] == MIN)
  # 負の受け手と 2 未満の base の digits は、Spinel が Math::DomainError でなく ArgumentError を出す（reports/2026-12-13-int-digits-check-order.md）
  next true if f == "digits" && x.negative? && as[0].is_a?(Integer) && as[0] < 2
  r = x.public_send(f, *as.map(&arg))
  Array(r).any? { |v| v.is_a?(Integer) && !(MIN..MAX).cover?(v) }
rescue FloatDomainError
  true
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
# （`MIN.gcd(6)` は新しい Spinel がもう RangeError にしない（CRuby と同じ 2）が、意味論の Spinel モードはまだ RangeError。
# docs/decisions/2026-12-21-spinel-pin-bump.md の宿題）
OVERFLOWS = ["p(#{MAX}.lcm(#{MAX - 1}))", "p(#{MAX}.divmod(0.5))",
             "p((#{MIN + 1} - 1).divmod(-1))"].freeze
OVERFLOWS.each_with_index do |src, i|
  src += "\n"
  opath = File.join(build, "overflow#{i}.rb")
  File.write(opath, src)
  sp = run_spinel(opath, build, timeout: 120)
  compare.call("あふれ #{src.strip}（意味論(spinel) と Spinel）", sp, run_lean(JSON.generate(SpinelAst.program(src, opath)), "spinel", timeout: 120))
  unless sp.exc == "RangeError"
    ok = false
    puts "int-arrays-check: あふれ #{src.strip} で Spinel が RangeError にならなかった: #{sp.show[0, 300]}"
  end
end

abort "int-arrays-check: 失敗" unless ok
puts "int-arrays-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)、#{sp_cases.size} 個と #{OVERFLOWS.size} 個のあふれで Spinel と意味論(spinel) が一致）"
