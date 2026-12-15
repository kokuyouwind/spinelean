# Math の sqrt・exp・log・log2。docs/decisions/2026-12-15-math-functions.md

# 二次方程式の解
def roots(a, b, c)
  d = b * b - 4 * a * c
  return [] if d < 0
  s = Math.sqrt(d)
  [(-b + s) / (2.0 * a), (-b - s) / (2.0 * a)]
end

# 2 点間の距離
def dist(x1, y1, x2, y2)
  Math.sqrt((x2 - x1) ** 2 + (y2 - y1) ** 2)
end

# 連続複利
def continuous(p, r, t)
  p * Math.exp(r * t)
end

# 倍になるまでの年数
def doubling(r)
  Math.log(2) / Math.log(1.0 + r)
end

# 必要なビット数
def bits(n)
  Math.log2(n).floor + 1
end

p(roots(1, -3, 2))
p(roots(1, 2, 5))
p(roots(2.0, 1.0, -1.0))
p(dist(0, 0, 3, 4))
p(dist(1.5, 2.5, -3.0, 7.25))
p(continuous(1000.0, 0.05, 10))
p(doubling(0.07))
p(bits(255))
p(bits(256))
p(Math.sqrt(2))
p(Math.sqrt(0.0))
p(Math.sqrt(-0.0))
p(Math.sqrt(1.0 / 0))
p(Math.exp(1))
p(Math.exp(0))
p(Math.exp(-1.0 / 0))
p(Math.exp(710))
p(Math.exp(-700.5))
p(Math.log(1))
p(Math.log(5))
p(Math.log(0))
p(Math.log(1.0e-300))
p(Math.log2(8))
p(Math.log2(1024.0))
p(Math.log2(0.7))
p(Math.log2(7))

[-1, -1.0, -1.0 / 0, nil, "4", true].each do |v|
  begin
    p(Math.sqrt(v))
  rescue Math::DomainError => e
    puts "DomainError: #{e.message}"
  rescue TypeError => e
    puts "TypeError: #{e.message}"
  end
end

begin
  Math.log(-1)
rescue Math::DomainError => e
  puts e.message
end
begin
  Math.log2(-0.5)
rescue Math::DomainError => e
  puts e.message
end
