# 配列から直接作った `each_slice` の Enumerator を一番内側にする

docs/decisions/2026-12-08-arr-slice-enumr.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`blockLoop_slice_stops`**・**`each_slice_stops`** | 組み込みの `Array#each_slice` は、ブロックが `break` か例外で抜けてよい形でも区切りを順に渡す（`ArrSliceEnumrLemmas.lean`。`blockLoop_slice_inv`・`each_slice_inv` の一般化） |
| **`arr_slice_enumr_chunkStopsE`** | 配列の `each_slice(n)` の Enumerator の `%each_pack` は、区切りの新しい配列を順に渡す（`ChunkStopsE`） |
| **`arr_slice_wi_reverse_each_stopsE`** | その `with_index(o)` の Enumerator の `reverse_each { ... }` は、後ろの区切りから組 `[区切り, 位置]` を渡す（例外で抜けてよい形） |
| **`Specs.ArrSliceEnumr.arr_slice_wi_rev_call`** | `xs.each_slice(k).with_index(1).reverse_each { \|s, i\| raise IndexError if i < m; t += s.length }` を `rescue` で囲んだメソッドは `L - min L ((m - 1).toNat * k)` を返し、出力を変えない（tests/programs/arr_slice_enumr.rb） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/arr_slice_enumr.rb` を足した（CRuby と意味論の出力が一致する。
Spinel はコンパイル時に断る）。

## 信頼する基盤

変えていない。
