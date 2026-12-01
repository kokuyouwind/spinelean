# spinel-bug: reports/2026-12-01-range-sum-truncated.md
# 段階18: 要素が 2^30 個を超える Range の sum。結果は int64 に収まる（4611686016981624750）が、Spinel は範囲を配列にするときに
# 2^30 個で黙って切り詰め、576460752840294400（1 から 2^30 までの和）を出す。Lean(spinel) は対象外、Lean(cruby) は CRuby と同じ
puts (1..3037000499).sum
