# 始まりが Integer で終わりが Float の無限大の Range（a..INF）の each を、渡った値が m に当たったところで break する。
# 当たれば当たるまでの回数を返し、当たらなければ終わらない（docs/decisions/2026-12-11-inf-range-fuel.md）。ここでは当たる引数でだけ呼ぶ。

# (a..inf).each は a, a + 1, ... を渡す。a <= m なら m - a + 1 回で当たり、m < a なら終わらない
def count_to_inf(a, m)
  inf = 1.0 / 0
  c = 0
  (a..inf).each { |i| c += 1; break if i == m }
  c
end

# 端を含まない (a...inf) も同じ
def count_to_inf_excl(a, m)
  inf = 1.0 / 0
  c = 0
  (a...inf).each { |i| c += 1; break if i == m }
  c
end

p count_to_inf(3, 7), count_to_inf(-2, -2), count_to_inf(0, 100)
p count_to_inf_excl(1, 4)
