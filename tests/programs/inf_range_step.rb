# spinel-bug: reports/2026-12-11-inf-range-float-step.md
# spinel-bug: reports/2026-12-11-neg-inf-range-step.md
# 端が Float の無限大の Range（docs/decisions/2026-12-11-inf-range-step.md）。
# (a..inf).step(d) と (a..-inf).step(-d) は、終わりのない a.step(nil, d) と同じく i * d + a（Float）を渡し続ける。
# 始まりが負の無限大の Range は、cover? と include? では終わりだけで決まり、終わりが負の無限大の Range の each は何も渡さない。

# (a..inf).step(d) の値のうち、はじめて lim を越える値
def first_over(a, d, lim)
  inf = 1.0 / 0
  (a..inf).step(d) { |x| if x > lim then break x end }
end

# 端を含まない (a...inf) でも同じ
def first_over_excl(a, d, lim)
  inf = 1.0 / 0
  (a...inf).step(d) { |x| if x > lim then break x end }
end

# 始まりと幅が Float の (0.5..inf).step(0.25)
def first_over_quarter(lim)
  inf = 1.0 / 0
  (0.5..inf).step(0.25) { |x| if x > lim then break x end }
end

# 始まりが Integer で幅が Float の (a..inf).step(0.5)
def first_over_half(a, lim)
  inf = 1.0 / 0
  (a..inf).step(0.5) { |x| if x > lim then break x end }
end

# 幅が負の (a..-inf).step(d) の値のうち、はじめて lim を下回る値
def first_under(a, d, lim)
  ninf = -1.0 / 0
  (a..ninf).step(d) { |x| if x < lim then break x end }
end

# 始まりが負の無限大の Range の cover? と include?
def neg_cover(b, x)
  ninf = -1.0 / 0
  (ninf..b).cover?(x)
end

def neg_include_excl(b, x)
  ninf = -1.0 / 0
  (ninf...b).include?(x)
end

# 終わりが負の無限大の Range の each は何も渡さない
def neg_each_count(a)
  ninf = -1.0 / 0
  c = 0
  (a..ninf).each { |i| c += 1 }
  c
end

p first_over(1, 3, 10)
p first_over_excl(2, 3, 9)
p first_over(-3, 1, -3)
p first_over_quarter(1.6)
p neg_cover(3, -100)
p neg_cover(3, 4)
p neg_include_excl(0, -1)
p neg_include_excl(0, 0)
p neg_each_count(5)
p first_over_half(1, 2)
p first_under(1, -2, -6)
