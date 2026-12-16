# Float の to_r・rationalize と、Rational の Float の指数（docs/decisions/2026-12-16-complex-polar-float-rat.md）
p 0.5.to_r
p 0.1.to_r
p 3.75.to_r
p(-0.25.to_r)
p 0.0.to_r
p 1.0e10.to_r
p 0.1.rationalize
p 3.75.rationalize
p(-0.3.rationalize)
p 0.333.rationalize
p 3.14159.rationalize
p 1.0e-5.rationalize
p 123456.789.rationalize
p 100.0.rationalize
p 0.0.rationalize
p Rational(1, 4) ** 0.5
p Rational(9, 4) ** Rational(1, 2)
p Rational(2, 3) ** 2.0
p Rational(1, 2) ** -1
begin
  (0.0 / 0).to_r
rescue FloatDomainError => e
  puts e.message
end
begin
  (1.0 / 0).rationalize
rescue FloatDomainError => e
  puts e.message
end
