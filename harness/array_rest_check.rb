# frozen_string_literal: true

# Array のメソッドの続き（docs/decisions/2026-12-13-array-rest.md）のランダムな差分テスト。
#
# 小さな Integer の配列で、`===`・パターンつきの one?・all?・any?・none?・ブロックつきの one?・grep・grep_v（ブロックあり・なし）・
# 位置つきの fill とブロックつきの fill・rfind・each_entry・fetch_values・ブロックつきの sort・sort! を呼ぶプログラムを作って、
# CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
# --cruby-only では、CRuby と意味論だけを比べ、Spinel が CRuby と違う形も混ぜる。
#
#   harness/array_rest_check.rb [--seed N] [--count N] [--cruby-only]

require_relative "runners"

seed = 1
count = 200
cruby_only = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--cruby-only" then cruby_only = true
  else abort "usage: harness/array_rest_check.rb [--seed N] [--count N] [--cruby-only]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }
num = -> { rng.rand(-4..6) }
ary = -> { "[#{Array.new(rng.rand(0..5)) { num.() }.join(', ')}]" }
range = -> { a = rng.rand(-6..6); "(#{a}#{pick.(%w[.. ...])}#{a + rng.rand(-2..5)})" }
# パターン（`===` で比べる）: Integer・Range・配列
pat = -> { pick.([num.().to_s, range.(), ary.()]) }
cond = -> { k = num.(); pick.(["v > #{k}", "v.even?", "v == #{k}", "v < #{k}"]) }
# fill の位置の引数（Integer・nil・Range）
fpos = -> { pick.([rng.rand(-7..6).to_s, rng.rand(-7..6).to_s, "nil", range.()]) }
# 数と並べる位置（Range と数を並べると CRuby は TypeError）
fidx = -> { pick.([rng.rand(-7..6).to_s, rng.rand(-7..6).to_s, "nil"]) }
# Spinel は数が 0 で長さより後ろから始まる fill で配列を伸ばさないので、Spinel と比べるときは 0 を入れない
flen = -> { n = rng.rand(-2..5); n = 1 if n.zero? && !cruby_only; pick.([n.to_s, "nil"]) }

array_case = lambda do
  x = ary.()
  case rng.rand(12)
  when 0 then "p(#{x} === #{rng.rand(3).zero? ? x : ary.()})"
  when 1 then "p(#{x}.#{pick.(%w[one? all? any? none?])}(#{pat.()}))"
  when 2 then "p(#{x}.one? { |v| print v; #{cond.()} })"
  when 3
    f = pick.(%w[grep grep_v])
    rng.rand(2).zero? ? "p(#{x}.#{f}(#{pat.()}))" : "p(#{x}.#{f}(#{pat.()}) { |v| print v; v * 10 })"
  when 4
    # Spinel は長さより後ろから始まる空の Range で配列を伸ばさないので、Spinel と比べるときは Range を入れない
    pos = -> { a = fpos.(); !cruby_only && a.start_with?("(") ? fidx.() : a }
    argsv = [[pos.()], [fidx.(), flen.()]].map { |a| a.join(", ") }
    "x = #{x}\np(x.fill(#{num.()}, #{pick.(argsv)}))\np(x)"
  when 5
    # Spinel はブロックつきの fill の位置の nil を TypeError にし、前にはみ出す Range で RangeError にならない
    # （tests/programs/array_fill_block_spinel_bugs.rb）ので、Spinel と比べるときは nil と Range を入れない
    plain = ->(f) { a = f.(); !cruby_only && (a == "nil" || a.start_with?("(")) ? "1" : a }
    argsv = ["", "(#{plain.(fpos)})", "(#{plain.(fidx)}, #{plain.(flen)})"]
    "x = #{x}\np(x.fill#{pick.(argsv)} { |i| print i; i * i })\np(x)"
  when 6 then "p(#{x}.rfind { |v| print v; #{cond.()} })"
  when 7
    call = "#{x}.each_entry { |v| print v; v }"
    "y = #{call}\np(y)"
  when 8 then "p(#{x}.fetch_values(#{Array.new(rng.rand(0..3)) { rng.rand(-6..6) }.join(', ')}))"
  when 9
    blk = pick.(["b <=> a", "a <=> b", "b - a", "(a * 2 + 1) <=> (b * 2 + 1)"])
    "p(#{x}.sort { |a, b| #{blk} })"
  when 10
    blk = pick.(["b <=> a", "a <=> b", "a - b"])
    "x = #{x}\nx.sort! { |a, b| #{blk} }\np(x)"
  else
    cruby_only ? "p(#{x}.rfind(proc { :none }) { |v| #{cond.()} })" : "p(#{x}.one?(#{num.()}))"
  end
end

cases = Array.new(count) { array_case.call }

line = lambda do |src|
  "begin\n#{src}\nrescue ArgumentError => e\n  puts \"ArgumentError: \#{e.message}\"\n" \
    "rescue IndexError => e\n  puts \"IndexError: \#{e.message}\"\n" \
    "rescue RangeError => e\n  puts \"RangeError: \#{e.message}\"\nend\n"
end

build = File.join(ROOT, "build", "array_rest_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "array-rest-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

prog = cases.map(&line).join
path = File.join(build, cruby_only ? "cruby_only.rb" : "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "array-rest-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300)) unless cruby_only

abort "array-rest-check: 失敗" unless ok
puts "array-rest-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)#{cruby_only ? "" : "、Spinel と意味論(spinel)"} が一致）"
