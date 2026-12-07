# ブロックなしの `each_with_index` の Enumerator を `map` で回し、ブロックが例外で抜ける形

docs/decisions/2026-12-08-ewi-map-raise.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`arr_ewi_pack_stopsE`** | 配列の `each_with_index` の Enumerator の `%each_pack` は、`i` 番目に組 `[ys[i], i]` を渡す（`ChunkStopsE`。`ewi_pack_stopsE` の当てはめ。`EwiPackStopsLemmas.lean`） |
| **`range_ewi_pack_stopsE`** | Range の場合。`i` 番目に組 `[lo + i, i]` を渡す |
| **`Specs.EwiMapRaise.ewi_prefix_call`** | `xs.each_with_index.map { \|x, i\| raise IndexError if i >= m; t += x * i }` を `rescue IndexError` で囲んだメソッドは、回し切れば途中の和の配列、`m` 個目で抜ければ nil を返し、出力を変えない |
| **`Specs.EwiMapRaise.range_ewi_prefix_call`** | `(lo..hi).each_with_index.map { ... }` の版 |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/ewi_map_raise.rb` を足した（CRuby・Spinel・意味論で出力が一致する）。
