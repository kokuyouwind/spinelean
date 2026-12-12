# Float の残りのメソッド（eql?・===・between?・clamp・real・conj・conjugate・imag・imaginary・real?・angle・arg・phase・
# numerator・denominator と、桁数つきの truncate・桁数に Float を渡す round・floor・ceil・truncate）。
# docs/decisions/2026-12-13-float-more.md

# 0.0 から 1.0 の間に収めた割合
def ratio(x)
  x.clamp(0.0, 1.0)
end

# 範囲に入っているかを文字で
def grade(x)
  if x.between?(0.9, 1.0)
    "A"
  elsif x.between?(0.5, 0.9)
    "B"
  else
    "C"
  end
end

# 分数の形（分母は2の冪）
def frac(x)
  "#{x.numerator}/#{x.denominator}"
end

p(ratio(1.5))
p(ratio(-0.25))
p(ratio(0.75))
p(2.0.clamp(2, 3))
p(2.5.clamp(3, 4))
puts grade(0.95)
puts grade(0.5)
puts grade(0.1)
puts frac(0.75)
puts frac(-2.5)
puts frac(0.1)
puts frac(1.0e18)
p(0.0.numerator)
p(0.0.denominator)
nan = 0.0 / 0
inf = 1.0 / 0
p(inf.numerator)
p(inf.denominator)
p(nan.denominator)

p(2.5.eql?(2.5))
p(2.0.eql?(2))
p(0.0.eql?(-0.0))
p(nan.eql?(nan))
p(2.0 === 2)
p(nan === nan)

p(2.5.real)
p(2.5.conj)
p(-2.5.conjugate)
p(2.5.imag)
p(2.5.imaginary)
p(2.5.real?)
p(2.5.angle)
p(-2.5.arg)
p(-0.0.phase)
p(nan.angle)

p(3.14159.truncate(2))
p(-3.14159.truncate(2))
p(-0.0.truncate(1))
p(2.675.round(2.9))
p(2.675.floor(1.5))
p(2.675.ceil(1.5))
p(-2.675.truncate(2.5))

begin
  p(1.0.clamp(3.0, 2.0))
rescue ArgumentError
  puts "ArgumentError"
end
begin
  p(1.0.between?(nan, 2.0))
rescue ArgumentError
  puts "ArgumentError"
end
