# known-diff: float-pow-zero-nan
# Integer ** Float: 0 ** NaN は、CRuby（fix_pow）は C の pow を呼ぶ前に 0.0 を返すが、Spinel は pow(0.0, NaN) の NaN。
# 意味論の Spinel モードは Spinel に合わせる（docs/decisions/2026-12-15-float-pow.md）。
# 下書き: reports/2026-12-15-int-pow-zero-nan.md
nan = 0.0 / 0
p(0 ** nan)
p(0 ** 2.0)
p(0 ** -2.0)
