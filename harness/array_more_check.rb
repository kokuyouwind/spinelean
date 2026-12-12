# frozen_string_literal: true

# 配列のブロックなしのメソッドの続き（docs/decisions/2026-12-12-array-methods.md）のランダムな差分テスト。
#
# 要素の種類をそろえた小さな配列（Integer・String・Symbol）と、Integer の配列の配列で、`+`・`*`・`&`・`|`・`<=>`・at・fetch・
# values_at・`[i, n]`・slice・drop・compact・flatten・assoc・rassoc・product・transpose・rindex・one?・min(n)・max(n)・eql?・
# difference・union・intersection・intersect? と、書き換える uniq!・reverse!・sort!・fill・concat・push・append・delete_at・
# slice!・pop(n)・flatten!・replace・clear を呼ぶプログラムを作って、CRuby と意味論（CRuby モード）、Spinel と意味論
# （Spinel モード）を比べる。
#
#   harness/array_more_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/array_more_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)

# 要素の種類（Spinel は型を推論するので、1つの配列の中ではそろえる）
FAMILIES = [%w[0 1 2 3 -1], %w["a" "b" "c"], %w[:p :q :r]].freeze

pick = ->(xs) { xs.sample(random: rng) }
lit = ->(fam, min = 0) { "[#{Array.new(rng.rand(min..4)) { pick.(fam) }.join(', ')}]" }
idx = -> { rng.rand(-5..5).to_s }
# Integer の配列の配列（行の長さはそろえることもそろえないこともある）
nested = lambda do |width = nil|
  w = width || rng.rand(1..3)
  "[#{Array.new(rng.rand(0..3)) { lit_w = width ? w : rng.rand(1..3); "[#{Array.new(lit_w) { pick.(FAMILIES[0]) }.join(', ')}]" }.join(', ')}]"
end

READ_I = %w[at fetch slice drop].freeze
SET2 = %w[& | difference union intersection intersect?].freeze
READ0 = %w[compact one? to_a deconstruct].freeze
WRITE0 = %w[uniq! reverse! sort! clear compact!].freeze

var = 0
arr_case = lambda do
  fam = pick.(FAMILIES)
  x = lit.(fam)
  case rng.rand(14)
  when 0 then "p(#{x} + #{lit.(fam)})"
  when 1 then rng.rand(2).zero? ? "p(#{x} * #{rng.rand(0..3)})" : "p(#{x} * #{pick.(%w["-" "," ""])})"
  when 2
    f = pick.(SET2)
    %w[& |].include?(f) ? "p(#{x} #{f} #{lit.(fam)})" : "p(#{x}.#{f}(#{lit.(fam)}))"
  when 3 then "p(#{x} <=> #{lit.(fam)})"
  when 4
    f = pick.(READ_I)
    arg = f == "drop" ? rng.rand(0..5).to_s : idx.()
    f == "fetch" && rng.rand(2).zero? ? "p(#{x}.fetch(#{arg}, #{pick.(fam)}))" : "p(#{x}.#{f}(#{arg}))"
  when 5 then "p(#{x}.values_at(#{Array.new(rng.rand(0..3)) { idx.() }.join(', ')}))"
  when 6 then rng.rand(2).zero? ? "p(#{x}[#{idx.()}, #{rng.rand(0..4)}])" : "p(#{x}.slice(#{idx.()}, #{rng.rand(0..4)}))"
  when 7 then "p(#{x}.#{pick.(READ0)})"
  when 8 then "p(#{x}.#{pick.(%w[min max])}(#{rng.rand(0..4)}))"
  when 9 then "p(#{x}.rindex(#{pick.(fam)}))"
  when 10 then "p(#{x}.eql?(#{lit.(fam)}))"
  when 11
    n = nested.()
    case rng.rand(5)
    when 0 then "p(#{n}.flatten)"
    when 1 then "p(#{n}.flatten(#{rng.rand(0..2)}))"
    when 2 then "p(#{n}.#{pick.(%w[assoc rassoc])}(#{pick.(FAMILIES[0])}))"
    when 3 then "p(#{nested.(rng.rand(1..3))}.transpose)"
    else "p(#{lit.(FAMILIES[0])}.product(#{Array.new(rng.rand(0..2)) { lit.(FAMILIES[0]) }.join(', ')}))"
    end
  when 12
    var += 1
    g = "g#{var}"
    "#{g} = #{x}\np(#{g}.#{pick.(WRITE0)})\np(#{g})"
  else
    var += 1
    g = "g#{var}"
    call = case rng.rand(8)
           when 0 then "fill(#{pick.(fam)})"
           when 1 then "concat(#{Array.new(rng.rand(0..2)) { lit.(fam, 1) }.join(', ')})"
           when 2 then "#{pick.(%w[push append])}(#{Array.new(rng.rand(0..2)) { pick.(fam) }.join(', ')})"
           when 3 then "delete_at(#{idx.()})"
           when 4 then rng.rand(2).zero? ? "slice!(#{idx.()})" : "slice!(#{idx.()}, #{rng.rand(0..3)})"
           when 5 then "pop(#{rng.rand(0..4)})"
           when 6 then "replace(#{lit.(fam)})"
           else "flatten!"
           end
    "#{g} = #{x}\np(#{g}.#{call})\np(#{g})"
  end
end

cases = Array.new(count) { arr_case.call }

line = lambda do |src|
  "begin\n#{src}\nrescue IndexError => e\n  puts \"IndexError: \#{e.message}\"\nrescue ArgumentError => e\n  puts \"ArgumentError: \#{e.message}\"\nend\n"
end

build = File.join(ROOT, "build", "array_more_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "array-more-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

prog = cases.map(&line).join
path = File.join(build, "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "array-more-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300))

abort "array-more-check: 失敗" unless ok
puts "array-more-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)、Spinel と意味論(spinel) が一致）"
