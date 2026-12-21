# known-diff: float-rational-int64
# Float#denominator: 約分した分母が 2^63 以上になる小さな Float（5.0e-324 は 1 / 2^1074）は、CRuby では正確な分母を返す。
# 2026.10.25 の Spinel は int64 に収まる近い分数を探して違う値を返していた（5.0e-324.denominator が 1）が、3e1072e301 の Spinel は
# RangeError にし、意味論の Spinel モードも合わせた（docs/decisions/2026-12-21-semantics-follow-spinel.md）。
# 下書き: reports/2026-12-13-float-rational-int64.md
x = 5.0e-324
p x.numerator
p x.denominator
