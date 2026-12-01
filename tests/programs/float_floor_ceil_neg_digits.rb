# lean-out-of-model: spinel
# known-diff: spinel-float-round-negative-digits-double
# 段階13: Float#floor(ndigits) / Float#ceil(ndigits)（ndigits < 0）。CRuby は floor / ceil で Integer にしてから、
# Integer として 10^(-ndigits) の倍数に切り捨て / 切り上げる（正確）。Spinel は round(n) と同じく倍精度で計算するので、
# 2^53 を超えると違う値になり、10^400 は無限大になる（reports/2026-11-30-float-round-negative-digits.md に追記）。
# 意味論の Spinel モードでは対象外
puts 1234.5.floor(-2)
puts -1234.5.floor(-2)
puts 1234.5.ceil(-2)
puts -1234.5.ceil(-2)
puts 15.0.floor(-1)
puts 1.0e18.ceil(-2)
puts 9.2233720368547e18.floor(-1)
puts 1.23456789e25.ceil(-3)
puts 123.456.floor(-400)
puts (1.0 / 0.0).floor(-2)
