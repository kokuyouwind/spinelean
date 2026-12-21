# Integer ** Float: 0 ** NaN は、CRuby（fix_pow）は C の pow を呼ぶ前に 0.0 を返す。以前の Spinel（2026.10.25）は pow(0.0, NaN) の NaN を
# 返していたが、3e1072e301 の Spinel（sp_int_pow_float）は 0.0 を返し、意味論の Spinel モードもそれに合わせた
# （下書き reports/2026-12-15-int-pow-zero-nan.md は直った。docs/decisions/2026-12-21-semantics-follow-spinel.md）。
nan = 0.0 / 0
p(0 ** nan)
z = 0
p(z ** nan)
p(1 ** nan)
p(0 ** 2.0)
p(0 ** -2.0)
