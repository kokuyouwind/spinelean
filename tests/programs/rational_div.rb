# Rational の丸めと割り算（docs/decisions/2026-12-15-rational-complex.md）
[Rational(7, 2), Rational(-7, 2), Rational(5, 3), Rational(-5, 3), Rational(4)].each do |r|
  p [r.floor, r.ceil, r.round, r.truncate, r.to_i]
  p [r.floor(1), r.ceil(1), r.round(1), r.truncate(1)]
  p [r.floor(-1), r.round(-1)]
  p [r.div(2), r % 2, r.modulo(Rational(1, 3)), r.divmod(Rational(2, 3)), r.remainder(2)]
end
p Rational(123456, 1000).round(2)
p Rational(1, 2).round
p Rational(-1, 2).round
p Rational(3, 2).round
p 7 % Rational(2, 3)
begin
  Rational(1, 0)
rescue ZeroDivisionError => e
  p e.message
end
begin
  Rational(1, 3) / 0
rescue ZeroDivisionError => e
  p e.message
end
begin
  Rational(0) ** -1
rescue ZeroDivisionError => e
  p e.message
end
