# -0.001.round(2) は CRuby では -0.0。2026.10.25 の Spinel は桁数がリテラルのときだけ 0.0 にしていたが、
# 3e1072e301 の Spinel はどちらも -0.0 で、意味論の Spinel モードも合わせた（docs/decisions/2026-12-21-semantics-follow-spinel.md）。
x = -0.001
n = 2
puts x.round(n)
puts x.round(2)
