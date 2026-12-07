# ブロックなしの `each_with_index` の Enumerator の `each` を例外で抜ける形

docs/decisions/2026-12-08-ewi-each-stops.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`ewi_each_stopsE`** | 受け手の `each_with_index` が `i` 回目に値の列 `ys` の `i` 番目を読むなら、その `each_with_index` の Enumerator の `each { \|x, i\| ... }` は `ys[i]` と添字 `i` をブロックに渡し、ブロックは成功して進むか `break` か例外で抜けてよい（`EwiEachStopsLemmas.lean`） |
| **`arr_ewi_each_stopsE`** | 受け手が配列のときの当てはめ（ブロックは配列の番地を書き換えない） |
| **`range_ewi_each_stopsE`** | 受け手が Range のときの当てはめ（値は `rangeVals lo up x`） |
| **`Specs.EwiEachStops.ewi_upto_call`** | `xs.each_with_index.each { \|x, i\| raise IndexError if i >= m; t += x * i }` を `rescue IndexError` で囲んだメソッドは、最初の `min L m.toNat` 個の `x * i` の和を返し、出力を変えない（`tests/programs/ewi_each_stops.rb`） |
| **`Specs.EwiEachStops.range_ewi_upto_call`** | `(lo..hi).each_with_index` の同じ形 |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/ewi_each_stops.rb` を足した（CRuby・Spinel・意味論の出力が一致する）。

## 信頼する基盤

変えていない。
