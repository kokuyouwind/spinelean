# 数だけの配列から、同じ値の Rational・Complex を探す形（docs/decisions/2026-12-24-num-object-equality.md）。
# spinel-bug: reports/2026-12-24-num-array-rational-search.md

half = Rational(1, 2)
one = Complex(1, 0)
p [0.5].count(half)
p [1, 2].count(one)
p [1.0].include?(one)
