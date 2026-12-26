# lean-out-of-model: spinel
# 桁数 0 の丸めが int64 に収まらないとき、Spinel は桁数が変数なら値、リテラルの 0 なら RangeError。意味論は Spinel モードで対象外
z = 0
p 1.0e+20.ceil(z)
