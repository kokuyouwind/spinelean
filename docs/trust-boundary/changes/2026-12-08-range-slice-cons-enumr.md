# 段階156: Range から直接作った `each_slice`・`each_cons` の Enumerator を一番内側にする

docs/decisions/2026-12-08-range-slice-cons-enumr.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`SliceInvV`**・**`slice_blk_runEQ`** | `each_slice` の区切りを組み立てるブロックの本体の1回ぶんを、本体を走らせた結果について言う形（`EnumrSliceNextLemmas.lean`。`self` は任意の値）。`slice_blk_stepEQ` はその系として証明し直した |
| **`slice_blk_stepB`** | 同じブロックを組み込みの `each` が呼ぶ形（`blockO`、`RangeSliceConsEnumrLemmas.lean`） |
| **`each_range_stopsV`** | 途中で止まりうる `Range#each` の、渡す値を `rangeVals` で言う形 |
| **`range_each_cons_enumr`** | ブロックなしの `(lo..up).each_cons(n)` は Range と `each_cons` と `n` を覚えた Enumerator を作る |
| **`range_each_cons_stopsGEF`**・**`range_each_slice_stopsGEF`** | Range の `each_cons(n) { ... }`・`each_slice(n) { ... }` は窓・区切りの新しい配列を順に渡す（`ChunkStopsE`、例外・`break` で抜けてよい） |
| **`range_cons_pack_unfold`**・**`range_slice_pack_unfold`**・**`range_cons_enumr_chunkStopsE`**・**`range_slice_enumr_chunkStopsE`** | その Enumerator の `%each_pack` も同じ値を渡す |
| **`range_cons_wi_reverse_each_stopsE`**・**`range_slice_wi_reverse_each_stopsE`** | その `with_index(o)` の Enumerator の `reverse_each { ... }` は、後ろから組 `[窓・区切り, 位置]` を渡す |
| **`Specs.RangeSliceConsEnumr.range_slice_wi_rev_call`** | `(lo..up).each_slice(k).with_index(1).reverse_each { \|s, i\| raise IndexError if i < m; t += s.length }` を `rescue IndexError` で囲むと `L - min L ((m - 1).toNat * k)` を返す（tests/programs/range_slice_cons_enumr.rb） |
| **`Specs.RangeSliceConsEnumr.range_cons_wi_rev_call`** | `(lo..up).each_cons(k).with_index(1).reverse_each { \|w, i\| break if i < m; t += w.length }` は `k * min S (S + 1 - m).toNat`（`S = L + 1 - k`）を返す |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`slice_blk_stepEQ` は証明だけを `slice_blk_runEQ` 経由に書き直した。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/range_slice_cons_enumr.rb` を足した（CRuby と意味論の出力が一致する。
Spinel はコンパイル時に断る）。

## 信頼する基盤

変えていない。
