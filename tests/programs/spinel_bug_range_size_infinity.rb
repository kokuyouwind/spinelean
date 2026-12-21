# lean-out-of-model: spinel
# 終わりが Float の無限大の Range（1..Float::INFINITY）の size・count は CRuby では Infinity。
# Spinel は Integer（int64 の端の値）を返す。終わりのない 1.. では Spinel も Infinity。
inf = 1.0 / 0
p (1..inf).size
p (1..inf).count
p (1..).size
