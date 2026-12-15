# Rational の作り方・算術・比べ方・表示（docs/decisions/2026-12-15-rational-complex.md）
a = Rational(1, 3)
b = Rational(1, 6)
p a + b
p a - b
p a * b
p a / b
p Rational(3, -6)
p Rational(4)
p Rational(Rational(1, 2), 3)
p Rational(2, Rational(1, 3))
p a.numerator
p a.denominator
p a + 1
p a - 2
p a * 3
p a / 4
p 1 + a
p 2 - a
p 3 * a
p 1 / a
p a + 0.5
p 0.5 + a
p a ** 2
p a ** -2
p a ** 0
p Rational(-2, 3) ** 3
p a ** Rational(2)
p -a
p a == Rational(2, 6)
p a == 1
p Rational(2) == 2
p 2 == Rational(2)
p a != b
p a < b
p a <= b
p a > b
p a >= b
p 1 < a
p a <=> b
p a <=> 1
p a <=> "x"
p a.between?(0, 1)
p a.clamp(Rational(1, 2), 1)
p 3.to_r
p 1.quo(3)
p 6.quo(3)
p 1.quo(2.0)
p 3r
p 1/3r
p a.zero?
p Rational(0).zero?
p Rational(-1, 2).abs
p Rational(-1, 2).negative?
p a.positive?
p a.integer?
p a.to_s
p a.inspect
puts a
puts "a = #{a}"
p [a, b]
p a.is_a?(Rational)
p a.is_a?(Numeric)
p a.is_a?(Comparable)
p Rational(7, 2).to_f
p Rational(7, 2).to_i
p a.to_r
p a.eql?(Rational(1, 3))
p a.eql?(1)
p a.coerce(2)
p a.fdiv(2)
p a.abs2
p a.real
p a.imag
p a.rect
p a.conj
p a.nonzero?
p a.finite?
p a.infinite?
