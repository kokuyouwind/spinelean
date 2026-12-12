# Integer の残りのメソッド（** と pow、fdiv、to_s(base)、Comparable の between?・clamp、size、
# Numeric の実数としての問い合わせ）。docs/decisions/2026-12-13-int-more.md

# b を m で割った余りの e 乗（くり返し2乗）
def mod_pow(b, e, m)
  b.pow(e, m)
end

# 0 から 100 までに収める
def percent(x)
  x.clamp(0, 100)
end

# 平均（Float）
def mean(sum, n)
  sum.fdiv(n)
end

# 2進数の桁の数
def bin_width(n)
  n.to_s(2).size
end

# 2 乗の和
def sum_sq(a, b)
  a.abs2 + b ** 2
end

[7, -7, 0].each do |x|
  p x.magnitude
  p x.next
  p x.ord
  p x.to_i
  p x.to_int
  p x.size
  p x.abs2
  p x.numerator
  p x.denominator
  p x.real?
  p x.real
  p x.imag
  p x.conj
  p x.angle
  p x.eql?(7)
  p x.eql?(7.0)
  p x === 7
  p x === -7.0
  p x.between?(-7, 0)
  p x.clamp(-1, 1)
  p x.clamp(nil, 3)
  p x ** 3
  p x.pow(2, 5)
  p x.fdiv(2)
  p x.to_s(3)
end
puts mod_pow(4, 13, 497)
puts mod_pow(-3, 3, 5)
puts mod_pow(5, 3, -7)
puts percent(130)
puts percent(-4)
puts percent(42)
puts mean(7, 2)
puts mean(1, 3)
puts bin_width(255)
puts bin_width(256)
puts sum_sq(3, 4)
p 2 ** 0
p 0 ** 0
p(-1 ** 2)
p((-1) ** 5)
p 255.to_s(16)
p 35.to_s(36)
p 7.clamp(7.0, 9)
p 5.fdiv(0)
begin
  5.clamp(3, 1)
rescue ArgumentError => e
  puts e.message
end
begin
  5.pow(2, 0)
rescue ZeroDivisionError => e
  puts e.message
end
begin
  5.pow(-1, 3)
rescue RangeError
  puts "RangeError"
end
begin
  255.to_s(1)
rescue ArgumentError => e
  puts e.message
end
begin
  5 ** "a"
rescue TypeError
  puts "TypeError"
end
