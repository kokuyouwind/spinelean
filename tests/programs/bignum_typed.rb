# lean-out-of-model: spinel
# Spinel は変数の型を静的に決めるので、Bignum を代入したことのある変数は、int64 に収まる値になっても Bignum として計算する
# （RangeError にならず CRuby と一致する）。意味論は値で決めるので、int64 の外のリテラルを含むプログラムの RangeError は
# Spinel モードの意味論の対象外にする（docs/decisions/2026-12-18-bignum.md）
x = 2 ** 100
x = 3
p x * 9223372036854775807
