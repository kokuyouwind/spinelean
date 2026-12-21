# 終わりが Float の無限大の Range（1..Float::INFINITY）の size・count は CRuby では Infinity。
# 2026.10.25 の Spinel は Integer（int64 の端の値）を返していたが、3e1072e301 の Spinel は Infinity で、
# 意味論の Spinel モードも合わせた（docs/decisions/2026-12-21-semantics-follow-spinel.md）。
inf = 1.0 / 0
p (1..inf).size
p (1..inf).count
p (1..).size
