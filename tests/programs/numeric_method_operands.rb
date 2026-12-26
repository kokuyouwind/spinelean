# 数のメソッドに Rational・Complex・数でない値を渡す（docs/decisions/2026-12-26-numeric-methods.md）
def tried
  p yield
rescue ArgumentError, TypeError, NoMethodError, RangeError, FloatDomainError => e
  puts "#{e.class}: #{e.message}"
end

tried { 2**Rational(1, 2) }
tried { 4**Rational(-3, 1) }
tried { 0**Rational(0, 1) }
tried { (-1)**Rational(1, 2) }
tried { 10.fdiv(Complex(3, 0)) }
tried { 1.5 <=> Complex(2.5, 0) }
tried { 1.5 <=> /a/ }
tried { 1.coerce("2") }
tried { 1.coerce(:a) }
tried { 1.coerce(Rational(1, 2)) }
tried { Float(Complex(1, 2)) }
tried { Integer(Complex(3, 0.0)) }
tried { Integer([1]) }
tried { 1.5.rationalize(nil) }
tried { 1.5.rationalize(Float::INFINITY) }
tried { Rational(1, 2) + :a }
tried { Complex(1, 2) - [1] }

tried { 1.upto(Rational(7, 2)).to_a }
tried { 1.upto("a") { |x| p x } }
tried { 1.step(Rational(7, 2), Rational(1, 2)).to_a }
r = []
Rational(1, 2).step(3, 0.5) { |x| r << x }
p r
tried { 1.step(3, Complex(1, 2)) { |x| break x } }
tried { 1.step(3, true) { |x| break x } }

tried { [Rational(1, 2), "a"].sort }
tried { [3, 1, 2].sort { |a, b| Rational(a - b, 2) } }
tried { [0.1, 0.2, 0.3].sum }
tried { [0.1, 1r, 0.2].sum(0.0) }
tried { [2**70, 0.1, 0.2].sum(0.0) }
tried { (1..5).cover?(Rational(5, 2)) }
tried { (0.5..2.5).cover?(1..2) }
p 3.abs { 1 }, 3.5.to_i { 1 }
