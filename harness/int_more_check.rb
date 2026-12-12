# frozen_string_literal: true

# Integer の残りのメソッド（docs/decisions/2026-12-13-int-more.md）のランダムな差分テスト。
#
# int64 の端を含むランダムな Integer で magnitude・next・abs2・size などの引数のないメソッド、eql?・===・fdiv・to_s(base)・
# **・pow、Comparable の between?・clamp、pow(e, m) を呼ぶプログラムを作り、CRuby と意味論（CRuby モード）、
# Spinel と意味論（Spinel モード）を比べる。
# Spinel モードの意味論は、あふれの RangeError を rescue するのを対象外にする（Spinel は変数を Bignum に昇格させることがある）ので、
# 結果が int64 に収まらない呼び出しは Spinel と比べるプログラムから外し、代わりに rescue のない1行のプログラムで比べる。
#
#   harness/int_more_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/int_more_check.rb [--seed N] [--count N]"
  end
end

MAX = 9_223_372_036_854_775_807
MIN = -MAX - 1
UNARY = %w[magnitude next ord to_i to_int numerator real conj conjugate denominator imag imaginary real? angle arg phase
           abs2 size].freeze
FLOATS = ["2.5", "-0.5", "7.0", "-3.0", "0.0", "1.0e3"].freeze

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

# [式の文字列, 受け手, メソッド, 引数（Integer か Float の文字列）]
cases = Array.new(count) do
  x = pick.call
  f, as =
    case rng.rand(9)
    when 0, 1 then [UNARY.sample(random: rng), []]
    when 2 then [%w[eql? ===].sample(random: rng), [num.call]]
    when 3 then ["fdiv", [rng.rand(2).zero? ? FLOATS.sample(random: rng) : rng.rand(-2**53..2**53)]]
    when 4 then ["to_s", [rng.rand(0..40)]]
    when 5 then [%w[** pow].sample(random: rng), [rng.rand(0..70)]]
    when 6 then ["pow", [rng.rand(0..10**12), rng.rand(4).zero? ? pick.call : rng.rand(-1000..1000)]]
    else [%w[between? clamp].sample(random: rng), [num.call, num.call]]
    end
  x = rng.rand(-2**53..2**53) if f == "fdiv" && x.abs > 2**53
  x = rng.rand(-20..20) if f == "**" && rng.rand(2).zero?
  call = f == "**" ? "#{lit.call(x)} ** #{lit.call(as[0])}" : "#{lit.call(x)}.#{f}#{as.empty? ? "" : "(#{as.map(&lit).join(", ")})"}"
  [call, x, f, as]
end

line = lambda do |(call, *)|
  "begin\n  p(#{call})\nrescue ZeroDivisionError\n  puts \"ZeroDivisionError\"\nrescue RangeError\n  puts \"RangeError\"\n" \
    "rescue ArgumentError\n  puts \"ArgumentError\"\nend\n"
end

build = File.join(ROOT, "build", "int_more_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "int-more-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

prog = cases.map(&line).join
path = File.join(build, "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "int-more-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))

# 結果が int64 に収まらない呼び出し
overflow = lambda do |(_, x, f, as)|
  r = x.public_send(f, *as.map { |a| a.is_a?(String) ? Float(a) : a })
  r.is_a?(Integer) && !(MIN..MAX).cover?(r)
rescue ZeroDivisionError, RangeError, ArgumentError
  false
end
sp_cases = cases.reject(&overflow)
sp_prog = sp_cases.map(&line).join
sp_path = File.join(build, "spinel.rb")
File.write(sp_path, sp_prog)
sp_json = JSON.generate(SpinelAst.program(sp_prog, sp_path))
compare.call("意味論(spinel) と Spinel", run_spinel(sp_path, build, timeout: 300), run_lean(sp_json, "spinel", timeout: 300))

# あふれ: rescue のない1行のプログラムで、Spinel と意味論(spinel) がどちらも RangeError で止まる
OVERFLOWS = ["p(#{MAX}.next)", "p((#{MIN + 1} - 1).magnitude)", "p(#{MAX}.abs2)", "x = 3\np(x ** 40)"].freeze
OVERFLOWS.each_with_index do |src, i|
  src += "\n"
  opath = File.join(build, "overflow#{i}.rb")
  File.write(opath, src)
  sp = run_spinel(opath, build, timeout: 120)
  compare.call("あふれ #{src.strip}（意味論(spinel) と Spinel）", sp, run_lean(JSON.generate(SpinelAst.program(src, opath)), "spinel", timeout: 120))
  unless sp.exc == "RangeError"
    ok = false
    puts "int-more-check: あふれ #{src.strip} で Spinel が RangeError にならなかった: #{sp.show[0, 300]}"
  end
end

abort "int-more-check: 失敗" unless ok
puts "int-more-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)、#{sp_cases.size} 個と #{OVERFLOWS.size} 個のあふれで Spinel と意味論(spinel) が一致）"
