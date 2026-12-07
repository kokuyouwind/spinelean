# 段階138: Enumerator の `each_slice`・`each_cons` のブロックを例外で抜けてよい形に広げる

docs/decisions/2026-12-07-slice-cons-raise.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_each_slice_stopsGE`**・**`enumr_each_cons_stopsGE`** | Enumerator の `each_slice(n) { ... }`・`each_cons(n) { ... }` の一般形の、利用者のブロックが成功して進むか、`break` か例外で抜けてよい形（`ChunkStopsE`。中の約束も `ChunkStopsE`）（`SliceConsStopsELemmas.lean`） |
| **`enumr_slice_enumr_chunkStopsE`**・**`enumr_cons_enumr_chunkStopsE`** | それを Enumerator にした `%each_pack` の同じ形（`with_index` の一般の仕様に渡せる） |
| **`revChainS_each_slice_stopsE`**・**`revChainS_each_cons_stopsE`** | 一番内側を `reverse_each` で `m` 段（`m ≤ 1`）包んだ Enumerator の `each_slice`・`each_cons` の同じ形 |
| `enumr_each_slice_stopsLE` | `enumr_each_slice_stopsL` の `ChunkStopsE` 版 |
| **`revChainS_chunkStopsEL`** | `revChainS_chunkStopsE` に「`1 ≤ m` なら値を渡すときのヒープは `L` より長い」を足した形。`revChainS_chunkStopsE` はその系に書き直した（`EnumrRevSrcLemmas.lean`） |
| `slice_blk_stepE`・`cons_blk_stepE` | ブロックの1回ぶんの、利用者のブロックが例外で抜ける場合を足した形。`slice_blk_step`・`cons_blk_step` はその系に書き直した |
| **`Specs.SliceConsRaise.slice_wi_raise_call`** | `n.times.each_slice(k).with_index(1) { \|s, i\| raise IndexError if i > m; t += s.length }` を `rescue IndexError` で囲んだメソッドは `min n.toNat (m.toNat * k)` を返す（`tests/programs/slice_cons_raise.rb`） |
| **`Specs.SliceConsRaise.rev_slice_raise_call`** | `(lo..hi).each.reverse_each.each_slice(k) { ... }` で最初の `m` 個の区切りの長さを足して IndexError で抜けるメソッドは `min L (m.toNat * k)` を返す |
| **`Specs.SliceConsRaise.rev_cons_raise_call`** | `n.times.reverse_each.each_cons(2) { \|w\| raise IndexError if w[1] < m; t += w[0] * w[1] }` は、隣り合う2つの積を後ろの値が `m` より小さくなる手前まで足した和を返す |

## 主張の変更

凍結した主張は変えていない。既存の補題の主張も変えていない（`revChainS_chunkStopsE`・`slice_blk_step`・`cons_blk_step` は、強めた新しい
補題の系として証明だけを書き直した）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/slice_cons_raise.rb` を足した（CRuby・Spinel・意味論の出力が一致する）。
