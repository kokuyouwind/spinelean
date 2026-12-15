# Float の累乗（Float ** Integer・Float ** Float・Integer ** Float・Integer#pow(Float)）。
# docs/decisions/2026-12-15-float-pow.md

# 複利: 元金 p を年利 r で n 年
def compound(p, r, n)
  p * (1.0 + r) ** n
end

# 体積から一辺の長さ（立方根）
def side(v)
  v ** (1.0 / 3)
end

# 幾何平均
def geomean(a, b)
  (a * b) ** 0.5
end

p(compound(1000.0, 0.05, 10))
p(compound(100.0, 0.1, 0))
p(side(27.0))
p(side(2.0))
p(geomean(2.0, 8.0))
p(geomean(3.0, 5.0))

x = 2.5
p(x ** 2)
p(x ** 3)
p(x ** -1)
p(x ** 0)
p(x ** 1.5)
p(x ** -0.5)
p((-2.5) ** 3)
p((-2.0) ** 2.0)
p(1.5 ** 10)
p(10.0 ** -3)
p(2.0 ** 1024)
p(2.0 ** -1080)
p(2 ** 0.5)
p(3 ** -1.0)
p(10.pow(2.0))
p(0 ** -1.5)
p(1 ** 100.5)
p(4.0 ** 0.5)
p(0.0 ** -1)
p((-0.0) ** -3)
p((-0.0) ** 3)
inf = 1.0 / 0
p(inf ** -2)
p((-inf) ** 3)
p(0.5 ** inf)
p(2.0 ** -inf)
nan = 0.0 / 0
p(nan ** 0)
p(1.0 ** nan)
p(nan ** 2.0)
