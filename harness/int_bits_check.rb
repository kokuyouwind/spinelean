# frozen_string_literal: true

# Integer のビット演算（docs/decisions/2026-12-11-int-bits.md）のランダムな差分テスト。
#
# int64 の端を含むランダムな Integer で &・|・^・<<・>>・[]・bit_length・allbits?・anybits?・nobits? を呼ぶプログラムを作り、
# CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
# Spinel はリテラルどうしの演算をコンパイル時に多倍長で畳み込む（`1 << 64` が Bignum になる）ので、受け手は `id(...)` を通す。
# 結果が int64 に収まらない呼び出しは Spinel と比べるプログラムから外し、代わりに rescue のない1行のプログラムで比べる
# （Spinel の `a >> -k` はあふれを見ずに折り返す。reports/2026-12-11-shift-right-negative-overflow.md。あふれる `>>` は1行のほうにも入れない）。
# CRuby は大きすぎる幅で左へずらすと NoMemoryError になるので、0 でない受け手の左への幅は 200 までにする。
#
#   harness/int_bits_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/int_bits_check.rb [--seed N] [--count N]"
  end
end

MAX = 9_223_372_036_854_775_807
MIN = -MAX - 1
UNARY = %w[bit_length].freeze
BINARY = %w[& | ^ allbits? anybits? nobits?].freeze

rng = Random.new(seed)
pick = lambda do
  case rng.rand(5)
  when 0 then [MIN, MAX, MIN + 1, MAX - 1, 0, 1, -1, 2**62, -(2**62)].sample(random: rng)
  when 1 then rng.rand(-10..10)
  when 2 then rng.rand(-1000..1000)
  when 3 then rng.rand(-(2**32)..(2**32))
  else rng.rand(MIN..MAX)
  end
end
# 幅・桁: 小さい数が主で、ときどき int64 の端
width = lambda do
  case rng.rand(6)
  when 0 then [MIN, MAX, 64, -64, 63, -63].sample(random: rng)
  else rng.rand(-70..70)
  end
end
lit = ->(n) { n == MIN ? "(#{MIN + 1} - 1)" : n.to_s }

cases = Array.new(count) do
  case rng.rand(5)
  when 0 then [UNARY.sample(random: rng), pick.call, nil]
  when 1 then [%w[<< >>].sample(random: rng), pick.call, width.call]
  when 2 then ["[]", pick.call, width.call]
  else [BINARY.sample(random: rng), pick.call, pick.call]
  end
end
# 0 でない受け手を左へ大きくずらす呼び出しは CRuby で作れないので外す
left = ->(f, b) { f == "<<" ? b : -b }
cases.reject! { |f, a, b| %w[<< >>].include?(f) && a != 0 && left.call(f, b) > 200 }

call_src = lambda do |(f, a, b)|
  r = "id(#{lit.call(a)})"
  case f
  when "[]" then "#{r}[#{lit.call(b)}]"
  when "&", "|", "^", "<<", ">>" then "#{r} #{f} #{lit.call(b)}"
  else b ? "#{r}.#{f}(#{lit.call(b)})" : "#{r}.#{f}"
  end
end
HEAD = "def id(x)\n  x\nend\n"
line = ->(c) { "begin\n  p(#{call_src.call(c)})\nrescue RangeError\n  puts \"RangeError\"\nend\n" }

build = File.join(ROOT, "build", "int_bits_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "int-bits-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

prog = HEAD + cases.map(&line).join
path = File.join(build, "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "int-bits-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))

value = lambda do |(f, a, b)|
  case f
  when "[]" then a[b]
  when "<<", ">>" then left.call(f, b) > 200 ? 0 : a.public_send(f, b)
  else b ? a.public_send(f, b) : a.public_send(f)
  end
end
overflow = ->(c) { (r = value.call(c)).is_a?(Integer) && !(MIN..MAX).cover?(r) }
sp_cases = cases.reject(&overflow)
sp_prog = HEAD + sp_cases.map(&line).join
sp_path = File.join(build, "spinel.rb")
File.write(sp_path, sp_prog)
sp_json = JSON.generate(SpinelAst.program(sp_prog, sp_path))
compare.call("意味論(spinel) と Spinel", run_spinel(sp_path, build, timeout: 300), run_lean(sp_json, "spinel", timeout: 300))

# あふれ: rescue のない1行のプログラムで、Spinel と意味論(spinel) がどちらも RangeError で止まる
OVERFLOWS = [["<<", 1, 63], ["<<", 2**62, 1], ["<<", -1, 64], ["<<", 3, 200], ["<<", MIN, 1], ["<<", 5, MAX]].freeze
OVERFLOWS.each_with_index do |c, i|
  src = "#{HEAD}p(#{call_src.call(c)})\n"
  opath = File.join(build, "overflow#{i}.rb")
  File.write(opath, src)
  sp = run_spinel(opath, build, timeout: 120)
  compare.call("あふれ #{call_src.call(c)}（意味論(spinel) と Spinel）", sp,
               run_lean(JSON.generate(SpinelAst.program(src, opath)), "spinel", timeout: 120))
  unless sp.exc == "RangeError"
    ok = false
    puts "int-bits-check: あふれ #{call_src.call(c)} で Spinel が RangeError にならなかった: #{sp.show[0, 300]}"
  end
end

abort "int-bits-check: 失敗" unless ok
puts "int-bits-check: ok（#{cases.size} 個の呼び出しで CRuby と意味論(cruby)、#{sp_cases.size} 個と #{OVERFLOWS.size} 個のあふれで Spinel と意味論(spinel) が一致）"
