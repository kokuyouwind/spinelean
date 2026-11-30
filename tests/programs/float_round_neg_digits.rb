# lean-out-of-model: spinel
# known-diff: spinel-float-round-negative-digits-double
# 段階9: Float#round(ndigits)（ndigits < 0）。CRuby は to_i してから Integer として丸める（正確）。
# Spinel は倍精度の割り算と掛け算で計算するので 2^53 を超えると違う値になる（下の 9.2233720368547e18）。
# 意味論の Spinel モードでは対象外
puts 12345.678.round(-2)
puts 15.0.round(-1)
puts -15.0.round(-1)
puts 4.5.round(-1)
puts 1.0e18.round(-2)
puts 9.2233720368547e18.round(-1)
puts 1.23456789e25.round(-3)
puts 123.456.round(-400)
puts (1.0 / 0.0).round(-2)
