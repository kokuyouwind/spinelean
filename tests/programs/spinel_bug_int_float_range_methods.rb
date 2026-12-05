# spinel-bug: reports/2026-12-05-int-float-range-methods.md
# 始まりが Integer で終わりが Float の Range（1..2.5）で、ブロックつきの sum・初期値つきの inject・sort_by が
# Spinel では NoMethodError になる（each・map・select などは動く）。CRuby は Integer を渡して繰り返す。
p (1..2.5).sum { |i| i }
p (1..2.5).inject(10) { |a, i| a + i }
p (1..2.5).sort_by { |i| -i }
