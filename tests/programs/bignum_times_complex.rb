# lean-out-of-model: spinel
# Bignum と Complex の積は、Bignum を Complex にしてから掛けるので、虚部にも Float が混ざる（docs/decisions/2026-12-25-argument-errors.md）
z = Complex(1.0, 2)
p 3 * z
p (2**62 - 1) * Complex(1.0, 0)
p 2**62 * z
p z * 2**62
p 2**62 * Complex(1, 2.5)
p 2**62 * Complex(2, 3)
