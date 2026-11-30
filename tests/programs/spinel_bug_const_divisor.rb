# spinel-bug: reports/2026-11-29-constant-divisor-overflow-wraps.md
# `%` の右辺の定数式 9223372036854775807 + 1 は int64 をあふれる。Lean の Spinel モードは RangeError。
# Spinel はコンパイル時に -9223372036854775808 へラップして畳み込み、例外にならずに値を出す。
puts 1
puts(5 % (9223372036854775807 + 1))
