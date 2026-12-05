# spinel-bug: reports/2026-12-05-float-range-int-end.md
# 始まりが Float で終わりが Integer の Range（`0.5..3`）を変数に入れると、Spinel では終わりが Float になる
# （リテラルのまま呼べば Integer のまま）。CRuby は端の値をそのまま持つ。
q = 0.5..3
p q.end
p q.last
p q.max
p q.end + 1
r = 0.5...3
p r.last
