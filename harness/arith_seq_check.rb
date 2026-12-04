# frozen_string_literal: true

# 段階81（docs/decisions/2026-12-04-arith-seq.md）: ブロックなしの step が返す ArithmeticSequence の差分テスト。
#
# ランダムな始まり・終わり・幅（Integer と Float、逆向き、空の列、端を含まない Range、`(a..b) % s`）で ArithmeticSequence を作り、
# 2つのプログラムを実行して比べる。
#   - 共通: to_a・size・first(n)・map・include?・Integer だけの sum・last・last(n)。CRuby・Spinel・意味論（CRuby モード / Spinel モード）
#   - CRuby だけ: begin・end・step・exclude_end?・引数なしの first・==・next・each と each_with_index の値・端を含まない空の列の last。Spinel は ArithmeticSequence を
#     配列にするので違う（reports/2026-12-04-arith-seq-array.md）。CRuby と意味論（CRuby モード）で比べる
# CRuby の last は Float が絡むと each の値と食い違うことがあり、意味論の対象外にしたので、Integer だけの列で呼ぶ
# （Float の sum も意味論の対象外）。
#
#   harness/arith_seq_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 150
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/arith_seq_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)

def num(rng, float)
  return rng.rand(-12..12) unless float

  [rng.rand(-60..60) / 10.0, rng.rand(-600..600) / 100.0, rng.rand(-8..8) * 0.25].sample(random: rng)
end

cases = []
until cases.size >= count
  kind = %i[num num range_incl range_excl mod_incl mod_excl].sample(random: rng)
  float = rng.rand(3).zero?
  b = num(rng, kind == :num && float)
  e = num(rng, kind == :num && float && rng.rand(2).zero?)
  s = rng.rand(4).zero? ? -rng.rand(1..5) : rng.rand(1..5)
  s = [0.5, 0.25, 1.5, 0.3, -0.5, -1.25].sample(random: rng) if float
  next if (e - b) / s.to_f > 30
  recv =
    case kind
    when :num then rng.rand(5).zero? && s == 1 ? "#{b.inspect}.step(#{e.inspect})" : "#{b.inspect}.step(#{e.inspect}, #{s.inspect})"
    when :range_incl then "(#{b}..#{e}).step(#{s.inspect})"
    when :range_excl then "(#{b}...#{e}).step(#{s.inspect})"
    when :mod_incl then "((#{b}..#{e}) % #{s.inspect})"
    else "((#{b}...#{e}) % #{s.inspect})"
    end
  all_int = [b, e, s].all?(Integer)
  # 端を含まない空の列（`(5...5).step(2)`）の last は、CRuby が始まりから幅を引いた値を返す（Spinel は nil）
  odd_last = %i[range_excl mod_excl].include?(kind) && b == e
  cases << [recv, all_int && !odd_last, all_int && odd_last]
end

# 列ごとに変数を分ける（1つの変数に Integer の列と Float の列を入れると、Spinel の型の推論が変わる）。
# Float の sum は意味論の対象外（Kahan-Babuska の足し方）なので Integer だけの列で呼ぶ
common = cases.each_with_index.map do |(recv, all_int, _), i|
  n = rng.rand(0..4)
  q = "q#{i}"
  ints = all_int ? " \#{#{q}.sum.inspect} \#{#{q}.last.inspect} \#{#{q}.last(#{n}).inspect}" : ""
  "#{q} = #{recv}\nputs \"#{i}: \#{#{q}.to_a.inspect} \#{#{q}.size} \#{#{q}.first(#{n}).inspect} " \
    "\#{#{q}.map { |x| x * 2 }.inspect} \#{#{q}.include?(3)}#{ints}\"\n"
end
common << "begin\n  1.step(5, 0)\nrescue ArgumentError => e\n  puts e.message\nend\n"
common << "begin\n  (1..5).step(0.0)\nrescue ArgumentError => e\n  puts e.message\nend\n"
common << "begin\n  1.step(5, 1).last(-1)\nrescue ArgumentError => e\n  puts e.message\nend\n"
common << "p(1.step(30, 2).each { |x| break x * 10 if x > 6 })\n"

cruby_only = cases.each_with_index.map do |(recv, _, odd_last), i|
  other = cases[rng.rand(cases.size)][0]
  last = odd_last ? " \#{q.last.inspect}" : ""
  "q = #{recv}\nw = q.each_with_index { |x, j| x }\nr = q.each { |x| x }\n" \
    "puts \"#{i}: \#{q.begin.inspect} \#{q.end.inspect} \#{q.step.inspect} \#{q.exclude_end?} \#{q.first.inspect} " \
    "\#{q == #{recv}} \#{q == #{other}} \#{q == q.to_a} \#{r == q} \#{w.inspect}#{last}\"\n" \
    "begin\n  puts q.next.inspect\nrescue StopIteration\n  puts \"stop\"\nend\n"
end

# 段階84（docs/decisions/2026-12-04-endless-step.md）: キーワード引数の step と終わりのない step。
# - キーワード引数（`to:` を含む形）の ArithmeticSequence とブロックつきの呼び出しは、位置の引数の形と同じ値になるかを3者で比べる
# - 終わりのない列（`b.step`・`b.step(nil, s)`）の first(n)・first・size・take・find・break で止める each・ブロックつきの呼び出し、
#   段階85 から Integer の列の next・peek（3者で比べる）
# - `by:` だけの形（終わりがない）は Spinel が TypeError にする（reports/2026-12-04-step-by-only.md）ので CRuby と意味論で比べる。
#   Float が絡む終わりのない列にブロックを渡す形と、終わりが Float の無限大の形も Spinel が違うので同じ（T26）
kw_common = []
kw_cruby = []
cases.each_with_index do |(recv, _, _), i|
  m = recv.match(/\A(-?[\d.]+)\.step\((-?[\d.]+)(?:, (-?[\d.]+))?\)\z/) or next
  b, e, s = m[1], m[2], m[3] || "1"
  kw = ["#{b}.step(to: #{e}, by: #{s})", "#{b}.step(by: #{s}, to: #{e})", "#{b}.step(#{e}, by: #{s})", "#{b}.step(to: #{e})"]
  form = kw[i % kw.size]
  next if form == "#{b}.step(to: #{e})" && s != "1"

  k = "k#{i}"
  kw_common << "#{k} = #{form}\nacc#{i} = []\nret#{i} = #{form} { |x| acc#{i} << x }\n" \
               "puts \"#{i}: \#{#{k}.to_a.inspect} \#{#{k}.size} \#{#{k}.first(2).inspect} \#{acc#{i}.inspect} \#{ret#{i}.inspect}\"\n"
end
ends = []
20.times do |i|
  float = rng.rand(3).zero?
  b = float ? [0.5, -1.5, 2.25, 0.0].sample(random: rng) : rng.rand(-20..20)
  s = float && rng.rand(2).zero? ? [0.5, -0.25, 1.5].sample(random: rng) : [1, 2, 3, -1, -4].sample(random: rng)
  n = rng.rand(0..5)
  lim = rng.rand(-20..20)
  ends << [s == 1 && rng.rand(2).zero? ? "#{b}.step" : "#{b}.step(nil, #{s})", "#{b}.step(by: #{s})", n, lim, s, float]
end
ends.each_with_index do |(pos, kw, n, lim, s, float), i|
  cmp = s.to_f.positive? ? ">" : "<"
  body = ->(recv, tag) do
    v = "#{tag}#{i}"
    "#{v} = #{recv}\nsum#{tag}#{i} = 0\nbr#{tag}#{i} = #{recv} { |x| sum#{tag}#{i} += x; break x * 2 if x #{cmp} #{lim} }\n" \
      "puts \"#{tag}#{i}: \#{#{v}.first(#{n}).inspect} \#{#{v}.first.inspect} \#{#{v}.size} \#{#{v}.take(#{n}).inspect} " \
      "\#{#{v}.find { |x| x #{cmp} #{lim} }.inspect} \#{#{v}.each { |x| break x if x #{cmp} #{lim} }.inspect} " \
      "\#{br#{tag}#{i}.inspect} \#{sum#{tag}#{i}.inspect}\"\n"
  end
  # Float が絡む終わりのない列にブロックを渡すと、Spinel は TypeError か違う値（reports/2026-12-04-float-step-endless-block.md）
  (float ? kw_cruby : kw_common) << body.call(pos, "e")
  kw_cruby << body.call(kw, "b")
  # 段階85: 終わりのない列の外部イテレータ（next・peek）と first(n) の組み合わせ。Integer の列は Spinel も一致する
  unless float
    kw_common << "r#{i} = #{pos}\nputs \"n#{i}: \#{r#{i}.next.inspect} \#{r#{i}.next.inspect} \#{r#{i}.peek.inspect} " \
                 "\#{r#{i}.next.inspect} \#{r#{i}.first(#{n}).inspect} \#{r#{i}.next.inspect}\"\n"
  end
  kw_cruby << "q = #{pos}\nputs \"c#{i}: \#{q.next.inspect} \#{q.next.inspect} \#{q.peek.inspect} \#{q.each_with_index.first(2).inspect} " \
              "\#{q.begin.inspect} \#{q.end.inspect} \#{q.step.inspect} \#{q.exclude_end?} \#{q == #{kw}}\"\n" \
              "begin\n  q.last\nrescue RangeError => ex\n  puts ex.message\nend\n"
end
kw_common << "begin\n  1.step(nil, 0) { |x| break }\nrescue ArgumentError => ex\n  puts ex.message\nend\n"
kw_common << "begin\n  1.step(to: 5, by: 0)\nrescue ArgumentError => ex\n  puts ex.message\nend\n"
kw_cruby << "begin\n  1.step(by: 0) { |x| break }\nrescue ArgumentError => ex\n  puts ex.message\nend\n"
kw_cruby << "p 1.step(by: nil, to: 3).to_a\np(1.step(to: 3, by: nil) { |x| print x })\n"
# 終わりが幅の向きの Float の無限大なら、CRuby は Integer を渡す（Spinel は Float。reports/2026-12-04-step-float-inf-limit.md）
kw_cruby << "p(1.step(1.0 / 0, 2) { |x| p x; break x if x > 4 })\np(3.step(-1.0 / 0, -1) { |x| p x; break if x < 0 })\n"

build = File.join(ROOT, "build", "arith_seq_check")
FileUtils.mkdir_p(build)
ok = true
[["common", common.join, true], ["cruby_only", cruby_only.join, false],
 ["kw_endless", kw_common.join, true], ["kw_endless_cruby", kw_cruby.join, false]].each do |name, prog, with_spinel|
  path = File.join(build, "#{name}.rb")
  File.write(path, prog)
  json = JSON.generate(SpinelAst.program(prog, path))
  c = run_cruby(path, timeout: 60)
  abort "arith-seq-check: CRuby の実行が失敗した（#{name}）: #{c.show[0, 300]}" unless c.status.zero?
  runs = [["意味論(cruby)", run_lean(json, "cruby", timeout: 600)]]
  runs += [["Spinel", run_spinel(path, build, timeout: 300)], ["意味論(spinel)", run_lean(json, "spinel", timeout: 600)]] if with_spinel
  runs.each do |who, r|
    next if r.to_h == c.to_h

    ok = false
    cl = c.stdout.lines
    rl = r.stdout.to_s.lines
    idx = cl.each_index.find { |j| cl[j] != rl[j] }
    puts "arith-seq-check: #{name} の #{who} が違う（#{idx ? "#{idx + 1} 行目: CRuby #{cl[idx]&.chomp} / #{rl[idx]&.chomp}" : r.show[0, 300]}）"
  end
end
abort "arith-seq-check: 失敗（プログラムは #{build}）" unless ok
puts "arith-seq-check: ok（#{cases.size} 個の ArithmeticSequence。共通の使い方は CRuby・Spinel・意味論、ほかは CRuby と意味論で一致）"
