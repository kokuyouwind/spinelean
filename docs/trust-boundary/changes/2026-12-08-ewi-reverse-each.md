# ブロックなしの `each_with_index` の Enumerator を `reverse_each` で包んで回す形

docs/decisions/2026-12-08-ewi-reverse-each.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `ewiBlk_exc` | `%each_pack` が `each_with_index` に渡すブロックの1回で、利用者のブロックが例外で抜ける形（`EwiRevEachLemmas.lean`） |
| **`ewi_pack_stopsE`** | `each_with_index` の Enumerator の `%each_pack` を、書き換えてよい番地と例外を許した形（`ChunkStopsE`）で言ったもの。`i` 番目に新しい組の配列 `[ys[i], i]` を渡す（`ewiR`） |
| `ewiR_stab` | 番地 `lo` より前しか書き換えないなら `ewiR` は崩れない |
| **`ewi_reverse_each_stopsE`** | `each_with_index` の Enumerator を `reverse_each { ... }` で回すと、`i` 回目に組 `[ys[n - 1 - i], n - 1 - i]` を渡し、ブロックは成功して進むか `break` か例外で抜けてよい |
| `arr_ewi_reverse_each_stopsE`・`range_ewi_reverse_each_stopsE` | 上の、受け手が配列・Range の場合 |
| **`Specs.EwiRevEach.ewi_last_over_call`** | `xs.each_with_index.reverse_each { \|x, i\| if x > m; r = i; break; end }` のメソッドは、`m` を超える最後の要素の位置（なければ -1）を返し、出力を変えない（`tests/programs/ewi_rev_each.rb`） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/ewi_rev_each.rb` を足した（CRuby・Spinel・意味論の出力が一致する）。
