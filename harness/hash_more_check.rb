# frozen_string_literal: true

# Hash のブロックなしのメソッドの続きと、nil・true・false の `&`・`|`・`^`・`===`（docs/decisions/2026-12-12-hash-methods.md）の
# ランダムな差分テスト。
#
# キーと値の種類をそろえた小さな Hash（Symbol のキーと Integer の値、String のキーと Integer の値、Integer のキーと Symbol の値）で
# merge・values_at・fetch_values・slice・except・invert・key・rassoc・has_value?・value?・dig・assoc・to_h・flatten・<=・<・>=・>・
# eql?・compact・transform_keys・store・update・merge!・shift・clear・replace・default を呼び、nil・true・false の演算を混ぜた
# プログラムを作って、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
#
#   harness/hash_more_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/hash_more_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)

# キーと値の種類の組（Spinel は型を推論するので、1つの Hash の中ではそろえる）
FAMILIES = [
  [%w[:a :b :c :d], %w[0 1 2 3]],
  [%w["x" "y" "z"], %w[0 1 2]],
  [%w[1 2 3 4], %w[:p :q :r]],
].freeze

pick = ->(xs) { xs.sample(random: rng) }
lit = lambda do |(keys, vals), min = 0|
  ks = keys.sample(rng.rand(min..keys.size), random: rng)
  "{ #{ks.map { |k| "#{k} => #{pick.(vals)}" }.join(', ')} }"
end

# 引数に Hash を2つ以上渡すときの Hash。Spinel は `update` に空の `{}` と中身のある Hash を一緒に渡すと NoMethodError にする
# （reports/2026-12-12-hash-update-empty-literal-arg.md）ので、2つ以上のときは空にしない
args_of = lambda do |fam, n|
  n >= 2 ? Array.new(n) { lit.(fam, 1) } : Array.new(n) { lit.(fam) }
end

READ1 = %w[values_at fetch_values slice except].freeze
VAL1 = %w[key rassoc has_value? value?].freeze
KEY1 = %w[dig assoc].freeze
CMP = %w[<= < >= > eql?].freeze
READ0 = %w[invert to_h flatten compact default].freeze
WRITE = %w[update merge! replace].freeze
TRUTHY = %w[nil true false 1 "a"].freeze

var = 0
hash_case = lambda do
  fam = pick.(FAMILIES)
  keys, vals = fam
  h = lit.(fam)
  case rng.rand(10)
  when 0 then "p(#{h}.merge(#{args_of.(fam, rng.rand(0..2)).join(', ')}))"
  when 1 then "p(#{h}.#{pick.(READ1)}(#{Array.new(rng.rand(0..3)) { pick.(keys) }.join(', ')}))"
  when 2 then "p(#{h}.#{pick.(VAL1)}(#{pick.(vals)}))"
  when 3 then "p(#{h}.#{pick.(KEY1)}(#{pick.(keys)}))"
  when 4
    f = pick.(CMP)
    f == "eql?" ? "p(#{h}.eql?(#{lit.(fam)}))" : "p(#{h} #{f} #{lit.(fam)})"
  when 5 then "p(#{h}.#{pick.(READ0)})"
  when 6
    m = keys.sample(rng.rand(0..2), random: rng).map { |k| "#{k} => #{pick.(keys)}" }.join(", ")
    "p(#{h}.transform_keys({ #{m} }))"
  when 7
    var += 1
    g = "g#{var}"
    f = pick.(WRITE)
    arg = f == "replace" ? lit.(fam) : args_of.(fam, rng.rand(0..2)).join(", ")
    "#{g} = #{h}\np(#{g}.#{f}(#{arg}))\np(#{g})"
  when 8
    var += 1
    g = "g#{var}"
    f = pick.(%w[store shift clear])
    call = f == "store" ? "store(#{pick.(keys)}, #{pick.(vals)})" : f
    "#{g} = #{h}\np(#{g}.#{call})\np(#{g})"
  else
    # Spinel は String のキーの Hash の values_at で既定値を使わない（reports/2026-12-12-hash-values-at-string-default.md）ので、
    # 既定値のある Hash は String のキーにしない
    keys, vals = pick.(FAMILIES.reject { |ks, _| ks[0].start_with?('"') })
    var += 1
    g = "g#{var}"
    k = pick.(keys)
    "#{g} = Hash.new(#{pick.(vals)})\n#{g}[#{k}] = #{pick.(vals)}\np(#{g}.values_at(#{k}, #{pick.(keys)}))\np(#{g}.dig(#{pick.(keys)}))\np(#{g}.default)"
  end
end

nil_case = lambda do
  r = pick.(%w[nil true false])
  f = pick.(%w[& | ^ ===])
  case rng.rand(4)
  when 0 then "p(nil.#{pick.(%w[to_i to_f])})"
  else "p(#{r} #{f} #{pick.(TRUTHY)})"
  end
end

cases = Array.new(count) { rng.rand(5).zero? ? nil_case.call : hash_case.call }

line = ->(src) { "begin\n#{src}\nrescue KeyError => e\n  puts e.message\nend\n" }

build = File.join(ROOT, "build", "hash_more_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "hash-more-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

prog = cases.map(&line).join
path = File.join(build, "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "hash-more-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300))

abort "hash-more-check: 失敗" unless ok
puts "hash-more-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)、Spinel と意味論(spinel) が一致）"
