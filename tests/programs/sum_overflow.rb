# known-diff: spinel-int64-overflow
# 段階18: sum は左から1つずつ足す。Spinel は途中であふれたら RangeError（結果が int64 に収まっても）。Lean(spinel) も同じ
puts [9223372036854775807, -1, 1].sum
puts [1, 2, 3].sum(9223372036854775800)
puts [9223372036854775807, 1, -1].sum
