# frozen_string_literal: true

# 実証「Integer#times の裏づけ」（tests/programs/int_times.rb）の差分テスト。
#
# ランダムな受け手とブロックの本体（出力・next・break・ブロックの中の return・受け手の変数の書き換え・例外）で、
# 1. Ruby で書いた int_times(x) { ... } を CRuby・Spinel・意味論（CRuby モード / Spinel モード）で実行して比べる
# 2. 同じブロックの組み込みの x.times { ... } が、CRuby と意味論で 1. と同じ出力になることを確かめる
#    （Lean の定理 int_times_eq_times を、意味論の外の CRuby でも確かめる）。
#    Spinel の組み込みの times は、受け手の変数をブロックが書き換えると回数が変わる（既知のバグ。
#    reports/2026-11-30-times-receiver-reevaluated.md。`x += 1` では止まらない）ので、書き換えるブロックは Spinel で比べない
#
#   harness/int_times_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 60
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/int_times_check.rb [--seed N] [--count N]"
  end
end

src = File.read(File.join(ROOT, "tests", "programs", "int_times.rb"), encoding: "UTF-8")
defn = src[/^def int_times\(n\)\n.*?^end\n/m] or abort "int_times.rb に int_times の定義が見つかりません"

# ブロックの本体のひな形。i はブロックの引数、x は受け手の変数、acc は数える変数。
# mutates: 受け手の変数を書き換える
STEPS = [
  ["puts i", false],
  ["acc += i", false],
  ["acc = acc * 2 + i", false],
  ["next if i.odd?", false],
  ["next acc if i == %<k>d", false],
  ["break i * 7 if i == %<k>d", false],
  ["break if i >= %<k>d", false],
  ["return [i, acc] if i == %<k>d", false],
  ["puts \"i=\#{i} acc=\#{acc}\"", false],
  ["x = %<k>d", true],
  ["x += 1", true]
].freeze
RAISES = ["acc += 10 / (i - %<k>d)", "acc += [1, 2][i - %<k>d]"].freeze

rng = Random.new(seed)
cases = Array.new(count) do
  steps = Array.new(rng.rand(1..3)) { STEPS.sample(random: rng) }
  k = rng.rand(0..5)
  body = steps.map { |s, _| format(s, k: k) }
  n = [rng.rand(-2..7), rng.rand(0..12)].sample(random: rng)
  [n, body, steps.any? { |_, m| m }]
end

def method_src(name, n, body, form)
  call = form == :def ? "int_times(x)" : "x.times"
  "def #{name}\n  x = #{n}\n  acc = 0\n  r = #{call} do |i|\n#{body.map { |l| "    #{l}\n" }.join}  end\n  [r, x, acc]\nend\np #{name}\n"
end

build = File.join(ROOT, "build", "int_times_check")
FileUtils.mkdir_p(build)

def run_all(prog, path, build, with_spinel: true)
  File.write(path, prog)
  json = JSON.generate(SpinelAst.program(prog, path))
  rs = [["CRuby", run_cruby(path, timeout: 60)]]
  rs << ["Spinel", run_spinel(path, build, timeout: 120)] if with_spinel
  rs << ["意味論(cruby)", run_lean(json, "cruby", timeout: 300)]
  rs << ["意味論(spinel)", run_lean(json, "spinel", timeout: 300)]
  rs
end

ok = true
report = lambda do |label, rs, expected|
  rs.each do |name, r|
    next if r.to_h == expected.to_h
    ok = false
    puts "int-times-check: #{label}: #{name} が違う: #{r.show[0, 300]}"
  end
end

# 1. int_times の版（すべてのブロック）
prog_def = defn + cases.each_with_index.map { |(n, body, _), i| method_src("c#{i}", n, body, :def) }.join
rs_def = run_all(prog_def, File.join(build, "int_times_def.rb"), build)
c_def = rs_def.first[1]
abort "int-times-check: CRuby の実行が失敗した: #{c_def.show[0, 300]}" unless c_def.status.zero?
report.call("int_times", rs_def, c_def)

# 2. 組み込みの times の版（CRuby・意味論は全部、Spinel は受け手を書き換えないものだけ）
prog_bi = cases.each_with_index.map { |(n, body, _), i| method_src("c#{i}", n, body, :builtin) }.join
rs_bi = run_all(prog_bi, File.join(build, "int_times_builtin.rb"), build, with_spinel: false)
report.call("times", rs_bi, c_def)
pure = cases.each_with_index.reject { |(_, _, m), _| m }
prog_sp = pure.map { |(n, body, _), i| method_src("c#{i}", n, body, :builtin) }.join
prog_sp_def = defn + pure.map { |(n, body, _), i| method_src("c#{i}", n, body, :def) }.join
sp_bi = run_spinel(File.join(build, "int_times_builtin_sp.rb").tap { |f| File.write(f, prog_sp) }, build, timeout: 120)
c_sp_def = run_cruby(File.join(build, "int_times_def_sp.rb").tap { |f| File.write(f, prog_sp_def) }, timeout: 60)
report.call("times（受け手を書き換えないもの）", [["Spinel", sp_bi]], c_sp_def)

# 3. 例外で止まるブロック（1つずつ別のプログラム）
raised = 0
3.times do |j|
  n = rng.rand(3..6)
  body = ["acc += i", format(RAISES[j % RAISES.size], k: rng.rand(0..2))]
  rs1 = run_all(defn + method_src("e#{j}", n, body, :def), File.join(build, "int_times_exc_def#{j}.rb"), build)
  c1 = rs1.first[1]
  raised += 1 unless c1.status.zero?
  report.call("例外 #{j}（int_times）", rs1, c1)
  rs2 = run_all(method_src("e#{j}", n, body, :builtin), File.join(build, "int_times_exc_bi#{j}.rb"), build)
  report.call("例外 #{j}（times）", rs2, c1)
end
abort "int-times-check: 例外のケースで例外が起きなかった" if raised.zero?

abort "int-times-check: 失敗" unless ok
puts "int-times-check: ok（#{count} 個のブロックと例外 3 個。int_times は CRuby・Spinel・意味論で一致し、" \
     "組み込みの times と CRuby・意味論で一致。Spinel の組み込みとは受け手を書き換えない #{pure.size} 個で一致）"
