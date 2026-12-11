# frozen_string_literal: true

# Integer の問い合わせと割り算の仲間（docs/decisions/2026-12-11-int-queries.md）のランダムな差分テスト。
#
# int64 の端を含むランダムな Integer で positive?・negative?・nonzero?・integer?・finite?・infinite?・succ・pred・
# div・modulo・remainder・ceildiv を呼ぶプログラムを作り、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
# Spinel の ceildiv は途中の値のあふれで RangeError になる（reports/2026-12-11-ceildiv-intermediate-overflow.md）ので、
# 受け手か引数が int64 の最小値の ceildiv は Spinel と比べるプログラムに入れない。
# Spinel モードの意味論は、あふれの RangeError を rescue するのを対象外にする（Spinel は変数を Bignum に昇格させることがある）ので、
# 結果が int64 に収まらない呼び出しは Spinel と比べるプログラムから外し、代わりに rescue のない1行のプログラムで比べる。
#
#   harness/int_query_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/int_query_check.rb [--seed N] [--count N]"
  end
end

MAX = 9_223_372_036_854_775_807
MIN = -MAX - 1
UNARY = %w[positive? negative? nonzero? integer? finite? infinite? succ pred].freeze
BINARY = %w[div modulo remainder ceildiv].freeze

rng = Random.new(seed)
pick = lambda do
  case rng.rand(4)
  when 0 then [MIN, MAX, MIN + 1, MAX - 1, 0, 1, -1].sample(random: rng)
  when 1 then rng.rand(-10..10)
  when 2 then rng.rand(-1000..1000)
  else rng.rand(MIN..MAX)
  end
end
lit = ->(n) { n == MIN ? "(#{MIN + 1} - 1)" : n.to_s }

cases = Array.new(count) do
  if rng.rand(3).zero?
    [UNARY.sample(random: rng), pick.call, nil]
  else
    [BINARY.sample(random: rng), pick.call, pick.call]
  end
end

line = lambda do |(f, a, b)|
  call = b ? "#{lit.call(a)}.#{f}(#{lit.call(b)})" : "#{lit.call(a)}.#{f}"
  "begin\n  p(#{call})\nrescue ZeroDivisionError\n  puts \"ZeroDivisionError\"\nrescue RangeError\n  puts \"RangeError\"\nend\n"
end

build = File.join(ROOT, "build", "int_query_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "int-query-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

prog = cases.map(&line).join
path = File.join(build, "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "int-query-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))

overflow = lambda do |(f, a, b)|
  r = b ? a.public_send(f, b) : a.public_send(f)
  r.is_a?(Integer) && !(MIN..MAX).cover?(r)
rescue ZeroDivisionError
  false
end
sp_cases = cases.reject { |f, a, b| (f == "ceildiv" && (a == MIN || b == MIN)) || overflow.call([f, a, b]) }
sp_prog = sp_cases.map(&line).join
sp_path = File.join(build, "spinel.rb")
File.write(sp_path, sp_prog)
sp_json = JSON.generate(SpinelAst.program(sp_prog, sp_path))
compare.call("意味論(spinel) と Spinel", run_spinel(sp_path, build, timeout: 300), run_lean(sp_json, "spinel", timeout: 300))

# あふれ: rescue のない1行のプログラムで、Spinel と意味論(spinel) がどちらも RangeError で止まる
OVERFLOWS = [["succ", MAX, nil], ["pred", MIN, nil], ["div", MIN, -1]].freeze
OVERFLOWS.each_with_index do |(f, a, b), i|
  src = "p(#{b ? "#{lit.call(a)}.#{f}(#{lit.call(b)})" : "#{lit.call(a)}.#{f}"})\n"
  opath = File.join(build, "overflow#{i}.rb")
  File.write(opath, src)
  sp = run_spinel(opath, build, timeout: 120)
  compare.call("あふれ #{f}（意味論(spinel) と Spinel）", sp, run_lean(JSON.generate(SpinelAst.program(src, opath)), "spinel", timeout: 120))
  unless sp.exc == "RangeError"
    ok = false
    puts "int-query-check: あふれ #{f} で Spinel が RangeError にならなかった: #{sp.show[0, 300]}"
  end
end

abort "int-query-check: 失敗" unless ok
puts "int-query-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)、#{sp_cases.size} 個と #{OVERFLOWS.size} 個のあふれで Spinel と意味論(spinel) が一致）"
