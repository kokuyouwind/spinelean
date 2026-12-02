# frozen_string_literal: true

# 実証「to_s と to_i の往復」（tests/programs/int_base.rb）の差分テスト。
#
# 1. ランダムな整数・基数・文字列で int_to_s・str_to_i・roundtrip を呼ぶプログラムを作り、
#    CRuby・Spinel・意味論（CRuby モード / Spinel モード）で実行して stdout と終了ステータスを比べる。
# 2. 同じ値で、Ruby で書いた版と組み込みの Integer#to_s(base)・String#to_i(base) が同じかを、CRuby と Spinel で確かめる
#    （意味論は to_s(base)・to_i(base) を持たないので、この部分は CRuby と Spinel だけ）。
#    0x・0b・0o・0d の接頭辞のある文字列は、組み込みが読み飛ばし Ruby の版は読まないので除く。
#
#   harness/int_base_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 300
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/int_base_check.rb [--seed N] [--count N]"
  end
end

src = File.read(File.join(ROOT, "tests", "programs", "int_base.rb"), encoding: "UTF-8")
defs = src[/\A.*?(?=^puts )/m] or abort "int_base.rb にメソッドの定義が見つかりません"

rng = Random.new(seed)
int64_max = 2**63 - 1
alphabet = [" ", "\t", "-", "+", "_", "0", "1", "7", "9", "a", "f", "z", "A", "F", "Z", "x", "b", "o", "d", "g", "/", ":", "@", "[", "`", "{"]
rand_int = lambda do
  case rng.rand(4)
  when 0 then rng.rand(-1000..1000)
  when 1 then rng.rand(-int64_max..int64_max)
  when 2 then [0, 1, -1, int64_max, -int64_max, 35, 36, -36].sample(random: rng)
  else rng.rand(-(2**20)..2**20)
  end
end
rand_str = lambda do
  loop do
    s = Array.new(rng.rand(0..8)) { alphabet.sample(random: rng) }.join
    next if s.sub(/\A[ \t]*[+-]?/, "") =~ /\A0[xXbBoOdD]/ # 接頭辞は対象外
    break s
  end
end
cases = Array.new(count) { [rand_int.call, rng.rand(2..36), rand_str.call, rng.rand(2..36)] }

lit = ->(s) { s.inspect }
build = File.join(ROOT, "build", "int_base_check")
FileUtils.mkdir_p(build)

# 1. CRuby・Spinel・意味論
prog1 = defs + cases.map { |n, b, s, sb| "puts int_to_s(#{n}, #{b})\nputs roundtrip(#{n}, #{b})\nputs str_to_i(#{lit[s]}, #{sb})\n" }.join
f1 = File.join(build, "int_base_semantics.rb")
File.write(f1, prog1)
c = run_cruby(f1, timeout: 60)
sp = run_spinel(f1, build, timeout: 60)
json = JSON.generate(SpinelAst.program(prog1, f1))
lc = run_lean(json, "cruby", timeout: 300)
ls = run_lean(json, "spinel", timeout: 300)
ok = true
[["CRuby", c], ["Spinel", sp], ["意味論(cruby)", lc], ["意味論(spinel)", ls]].each do |name, r|
  next if r.to_h == c.to_h
  ok = false
  puts "int-base-check: #{name} が CRuby と違う: #{r.show[0, 300]}"
end
abort "int-base-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?

# 2. 組み込みとの比較（CRuby・Spinel）
prog2 = defs + cases.map { |n, b, s, sb|
  "puts int_to_s(#{n}, #{b}) == #{n}.to_s(#{b})\nputs str_to_i(#{lit[s]}, #{sb}) == #{lit[s]}.to_i(#{sb})\n"
}.join
f2 = File.join(build, "int_base_builtin.rb")
File.write(f2, prog2)
expected = "true\n" * (2 * count)
[["CRuby", run_cruby(f2, timeout: 60)], ["Spinel", run_spinel(f2, build, timeout: 60)]].each do |name, r|
  next if r.stdout == expected && r.status.zero?
  ok = false
  bad = r.stdout.lines.each_with_index.reject { |l, _| l == "true\n" }.first(3).map { |_, i| i }
  puts "int-base-check: #{name} で組み込みと違う行: #{bad.inspect} #{r.show[0, 200]}"
end

abort "int-base-check: 失敗" unless ok
puts "int-base-check: ok（#{count} 組。CRuby・Spinel・意味論が一致し、CRuby と Spinel で組み込みの to_s(base)・to_i(base) と一致）"
