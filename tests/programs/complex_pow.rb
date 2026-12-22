# Complex の arg・polar と `**`、整数と Float が混ざる Complex、Float の i・to_c（docs/decisions/2026-12-22-complex-pow-arg.md）
p Complex(1, 2).arg
p Complex(1, 2).angle
p Complex(1, 2).phase
p Complex(1, 2).polar
p Complex(1, -2).polar
p Complex(3, 4).arg
p Complex(2.5, -1.5).polar
p Math.atan(2.0)
p Math.atan(0.5)
p Math.atan2(2.0, 4)
p Math.atan2(-1.5, 1)
p 2.5.i
p 2.5.to_c
p 2.5.to_c + 1
p 2.5.i * 2
p 2.5.i + 1.0
p 2.5.i * Complex(1, 2)
p 2.5.i.rect
p 2.5.to_c.polar
p(-0.0.i)
p Complex(1.5, 2) + Complex(1, 1)
p Complex(1, 2.5) - 1
p Complex(1.5, 2) / Complex(3, 4)
p Complex(1, 2.5) / Complex(0.5, 2)
p Complex(1.5, 2).conj
p Complex(1.5, 2).abs2
p Complex(1.5, 2).fdiv(2)
p Complex(1, 2) ** 0.5
p Complex(1, 2) ** 2.5
p Complex(1, 2) ** 2.0
p Complex(1, 2) ** 0.0
p Complex(1, 2) ** Rational(1, 2)
p Complex(1, 2) ** Rational(4, 2)
p Complex(1, 2) ** Complex(2, 0)
p Complex(1, 2) ** Complex(0, 1)
p Complex(1, 2) ** Complex(0.5, -1.0)
p Complex(1, 2) ** Complex(0.0, 0.0)
p Complex(3, 0) ** 0.5
p Complex(-4, 0) ** 0.5
p Complex(0, 0) ** Complex(1, 2)
p Complex(1.5, 2.5) ** 2
p Complex(1.5, 2.5) ** 3
p Complex(1.5, 2) ** 3
p Complex(1.5, 2.5) ** -1
p Complex(1.5, 2.5) ** 0
p Complex(1.5, 2.5) ** 1
p Complex(1.5, 2.5) ** 0.5
p Complex(3, 3) ** 4
p Complex(2, -2) ** 3
p Complex(-2, 0) ** 5
p Complex(0, 2) ** 7
begin
  Complex(0, 0) ** -1
rescue ZeroDivisionError => e
  puts e.message
end
