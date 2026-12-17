# Integer・Float・Rational の rationalize(eps)（docs/decisions/2026-12-17-rationalize-eps.md）
p 12.rationalize(5)
p 12.rationalize(0.5)
p(-7.rationalize(Rational(1, 3)))
p 1.333.rationalize(0.01)
p 1.333.rationalize(Rational(1, 100))
p 1.333.rationalize(1)
p 2.5.rationalize(1.5)
p 0.3.rationalize(0.05)
p(-0.3.rationalize(0.01))
p 3.14159.rationalize(0.001)
p 3.14159.rationalize(Rational(1, 1000))
p 0.1.rationalize(-0.01)
p Rational(1, 3).rationalize(Rational(1, 2))
p Rational(1, 3).rationalize(0)
p Rational(5033165, 16777216).rationalize(Rational(1, 100))
p Rational(5033165, 16777216).rationalize(0.01)
p Rational(-5033165, 16777216).rationalize(Rational(1, 10))
p Rational(22, 7).rationalize(Rational(1, 50))
p Rational(355, 113).rationalize(1)
eps = 0.001
xs = [0.25, 0.7, 1.41421, 2.71828]
xs.each { |x| p x.rationalize(eps) }
