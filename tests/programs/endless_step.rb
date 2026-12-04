# 段階84: 終わりのない step と、キーワード引数の step（docs/decisions/2026-12-04-endless-step.md）
# Spinel は to: なしの step(by: s) を TypeError にする（reports/2026-12-04-step-by-only.md、回帰は
# tests/programs/spinel_bug_step_by_only.rb）ので、終わりのない列は位置の引数の step(nil, s) で書く

# a から s ずつ進んで、はじめて lim を越えた値（終わりのない step を break で止める）
def first_over(a, s, lim)
  a.step(nil, s) { |x| break x if x > lim }
end

# a から b まで s ずつ進む値の和（キーワード引数の step にブロックを渡す）
def kw_sum(a, b, s)
  t = 0
  a.step(to: b, by: s) { |x| t += x }
  t
end

# 1 から n までの奇数（キーワード引数の、ブロックなしの step）
def odds_kw(n)
  1.step(by: 2, to: n).to_a
end

# 終わりのない列のはじめの k 個
def first_k(a, s, k)
  a.step(nil, s).first(k)
end

p first_over(1, 3, 10)
p first_over(20, 3, 10)
p first_over(-7, 5, 0)
p kw_sum(1, 10, 3)
p kw_sum(10, 1, -2)
p kw_sum(1, 0, 1)
p odds_kw(9)
p odds_kw(0)
p first_k(1, 2, 4)
p first_k(5, -3, 3)
p first_k(1, 1, 0)
p 1.step.size
p 1.step(nil, -2).size
p 1.step(9, by: 4).to_a
p 1.step(to: 3).to_a
p 1.0.step.first(3)
p 2.step(nil, 0.5).first(3)
r = []
3.step(to: -3, by: -2) { |x| r << x }
p r
p(5.step { |x| break x * 10 if x >= 7 })
begin
  1.step(nil, 0) { |x| break x }
rescue ArgumentError => e
  puts e.message
end
begin
  1.step(to: 5, by: 0)
rescue ArgumentError => e
  puts e.message
end
