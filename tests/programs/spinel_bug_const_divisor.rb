# known-diff: spinel-int64-overflow
# `%` の右辺の定数式 9223372036854775807 + 1 は int64 をあふれる。Spinel も Lean の Spinel モードも RangeError。
# （以前の Spinel はコンパイル時に -9223372036854775808 へラップして畳み込んでいた。upstream で直った）
puts 1
puts(5 % (9223372036854775807 + 1))
