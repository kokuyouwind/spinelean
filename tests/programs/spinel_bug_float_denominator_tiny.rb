# spinel-bug: reports/2026-12-13-float-rational-int64.md
# lean-out-of-model: spinel
# Float#numerator・denominator: 約分した分母が 2^63 以上になる小さな Float（5.0e-324 は 1 / 2^1074）は、CRuby では正確な分数を返すが、
# Spinel は int64 に収まる近い分数を探して違う値を返す（5.0e-324.denominator が 1）。意味論の Spinel モードは対象外にする。
x = 5.0e-324
p x.denominator
p x.numerator
y = 1.0e-19
p y.denominator
