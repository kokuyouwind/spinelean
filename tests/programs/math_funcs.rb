# Math モジュールの関数と定数（docs/decisions/2026-12-15-math-module.md）。
# sqrt・ldexp・frexp は値が1つに決まる。exp・log・log2・sin・cos は、ここに書いた値では丸めが決まる。

# 2 点の距離
def dist(x1, y1, x2, y2)
  Math.sqrt((x2 - x1) * (x2 - x1) + (y2 - y1) * (y2 - y1))
end

# 円の面積
def area(r)
  Math::PI * r * r
end

# 2 進の桁数（log2 の切り上げ）
def bits(n)
  Math.log2(n).ceil
end

p dist(0, 0, 3, 4)
p dist(1.5, -2.0, 4.0, 2.5)
p area(2.0)
p bits(1000)
p Math.sqrt(2)
p Math.sqrt(0.25)
p Math.exp(1)
p Math::E
p Math.log(Math::E)
p Math.log2(1024)
p Math.sin(Math::PI / 6)
p Math.cos(0)
p Math.ldexp(0.75, 4)
x = 48.0
p Math.frexp(x)
m, e = Math.frexp(x)
p Math.ldexp(m, e) == x
begin
  Math.sqrt(-4)
rescue Math::DomainError => err
  puts err.message
end
begin
  Math.log(nil)
rescue TypeError => err
  puts err.message
end
