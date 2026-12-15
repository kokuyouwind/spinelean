# lean-out-of-model: spinel
# known-diff: Spinel は Rational の分子・分母を int64 で持ち、あふれると RangeError（Spinel の docs/limitations.md「Rational precision and Complex components」）
# 大きな Rational（docs/decisions/2026-12-15-rational-complex.md）。CRuby は Bignum の分子・分母になる
p Rational(2**40, 3) * Rational(3, 2**40)
p Rational(10**10, 3) * Rational(10**10, 7)
