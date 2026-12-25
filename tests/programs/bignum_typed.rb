# Spinel は変数の型を静的に決めるので、Bignum を代入したことのある変数は、int64 に収まる値になっても Bignum として計算する
# （RangeError にならず CRuby と一致する。docs/decisions/2026-12-25-int-overflow.md）
x = 2 ** 100
x = 3
p x * 9223372036854775807
