# Complex の abs・arg・polar と、Float を部分にする Complex（docs/decisions/2026-12-16-complex-polar-float-rat.md）
a = Complex(3, 4)
p a.abs
p a.magnitude
p a.abs2
p Complex(3, 0).abs
p Complex(0, -4).abs
p Complex(-5, 0).arg
p Complex(0, 2).arg
p Complex(0, -2).arg
p Complex(2, 2).arg
p Complex(-2, 2).arg
p Complex(0, 0).polar
p Complex(1.5, 2.5)
p Complex(1.5, 2.5) + Complex(1.0, 1.0)
p Complex(1.5, 2.5) - 1.0
p Complex(1.5, 2.5) * 2.0
p Complex(1.5, 2.0) * Complex(2.0, 3.0)
p Complex(3, 4).fdiv(2)
p Complex(3, 4) / 2.0
p Complex(1.5, 2.5).real
p Complex(1.5, 2.5).imag
p Complex(1.5, 2.5).conj
p(-Complex(1.5, 2.5))
p Complex(1.5, 2.5) == Complex(1.5, 2.5)
p Complex(3.0, 0.0) == 3
puts Complex(1.5, -2.5)
puts Complex(1.5, 2.5).inspect
p Complex(3, 4).coerce(2)
p Complex(1, 2) ** 3
p Complex(0, 2) ** 3
p Complex(1, 1) ** 5
p Complex(1.5, 2.5).abs2
