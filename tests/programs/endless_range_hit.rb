# 終わりのない Range の繰り返しを、渡った値が m に当たったところで break する。当たれば当たるまでの回数を返し、
# 当たらなければ終わらない（docs/decisions/2026-12-11-endless-range-fuel.md）。ここでは当たる引数でだけ呼ぶ。

# (a..).each は a, a + 1, ... を渡す。a <= m なら m - a + 1 回で当たり、m < a なら終わらない
def count_to(a, m)
  c = 0
  (a..).each { |i| c += 1; break if i == m }
  c
end

# (..b).reverse_each は b, b - 1, ... を渡す。m <= b なら b - m + 1 回で当たり、b < m なら終わらない
def count_down_to(b, m)
  c = 0
  (..b).reverse_each { |i| c += 1; break if i == m }
  c
end

# (a..).step(d) は a, a + d, a + 2d, ... を渡す。a + n * d = m となる n があれば n + 1 回で当たり、なければ終わらない
def step_hits(a, d, m)
  c = 0
  (a..).step(d) { |x| c += 1; break if x == m }
  c
end

p count_to(3, 7), count_to(-2, -2), count_to(0, 100)
p count_down_to(5, 1), count_down_to(-3, -3)
p step_hits(1, 3, 10), step_hits(10, -4, -6), step_hits(4, 2, 4)
