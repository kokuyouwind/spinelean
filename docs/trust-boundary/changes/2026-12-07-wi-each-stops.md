# 段階133: with_index の Enumerator の each の一般の仕様（途中で抜けてよい形）

docs/decisions/2026-12-07-wi-each-stops.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_wi_each_stopsE`** | `with_index(o)` の Enumerator の `each` は、元の Enumerator の `%each_pack` が `ChunkStopsE` なら、`i` 番目の値と添字 `o + i` をブロックに渡し、ブロックは成功して進むか `break` か例外で抜けてよい（`WiEachStopsLemmas.lean`） |
| **`enumr_with_index_stopsE`** | ブロックつきの `with_index(o) { ... }` の同じ形 |
| **`arr_wi_each_stopsE`**・**`range_wi_each_stopsE`** | 元が配列・Range の `each` の Enumerator の当てはめ |
| **`enumr_wi_each_stopsW`**・**`times_wi_each_stopsW`** | 元の Enumerator が `ChunkStopsW` の形（`n.times` など）で、ブロックが例外で抜けない場合 |
| `wi_core_stopsE`・`wi_core_stopsW`・`wiBody_brk`・`wiBody_exc`・`fwdBlk2_exc` | 上の補題の部品 |
| **`Specs.WiEachStops.wsum_upto_call`** | `(lo..hi).each.with_index(1).each { \|x, i\| raise IndexError if i > m; t += x * i }` を `rescue IndexError` で囲んだ `wsum_upto(lo, hi, m)` は、最初の `min L m.toNat` 個の要素に添字を掛けた和を返す（`tests/programs/wi_each_stops.rb`） |

## 主張の変更

凍結した主張は変えていない。既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/wi_each_stops.rb` を足した（CRuby・Spinel・意味論の出力が一致する）。
