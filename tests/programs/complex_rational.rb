# lean-out-of-model: spinel
# known-diff: Spinel は Complex の部分を double で持ち、Rational の部分を Float にする（Spinel の docs/limitations.md「Rational precision and Complex components」）
# Rational を部分にする Complex と、割り算（docs/decisions/2026-12-15-rational-complex.md）
z = Complex(1, 2)
p Complex(Rational(1, 2), Rational(-1, 3))
puts Complex(Rational(1, 2), Rational(-1, 3))
p Complex(Rational(1, 2), 1) * 2
p Rational(1, 2) + z
p z + Rational(1, 2)
p Rational(1, 2).to_c
p Rational(1, 2).i
p Complex(Rational(1, 2), Rational(1, 3)).denominator
p Complex(Rational(1, 2), Rational(1, 3)).numerator
p Complex(1, 2) / Complex(1, 1)
p Complex(4, 2) / 2
p Complex(1, 2) / 3
p Complex(1, 2).quo(Complex(3, 4))
p 1 / Complex(1, 1)
