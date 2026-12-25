# known-diff: spinel-int64-overflow
# 大きな Rational（docs/decisions/2026-12-15-rational-complex.md）。CRuby は Bignum の分子・分母になる。
# Spinel は、もとの分子・分母が int64 に収まるのに結果が収まらなければ RangeError
p Rational(2**40, 3) * Rational(3, 2**40)
p Rational(10**10, 3) * Rational(10**10, 7)
