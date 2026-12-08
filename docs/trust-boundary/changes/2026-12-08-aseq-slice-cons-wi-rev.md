# 段階157: ArithmeticSequence を一番内側にした `each_slice`・`each_cons` の `with_index(o).reverse_each`

docs/decisions/2026-12-08-aseq-slice-cons-wi-rev.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`aseq_enum_chunkStopsE_upd`** | ArithmeticSequence の `%each_pack` の約束（`aseq_enum_chunkStopsE`）を、呼ぶときの状態の前提を呼び出しの前のヒープで言う形にしたもの |
| **`aseq_each_slice_stopsEW`**・**`aseq_each_cons_stopsEW`** | ArithmeticSequence の Enumerator の `each_slice(n) { ... }`・`each_cons(n) { ... }` は、`stepVals` の区切り・窓の新しい配列を順に渡す（`ChunkStopsE`、例外・`break` で抜けてよい） |
| **`aseq_slice_wi_reverse_each_stopsE`**・**`aseq_cons_wi_reverse_each_stopsE`** | その `with_index(o)` の Enumerator の `reverse_each { ... }` は、後ろから組 `[区切り・窓, 位置]` を渡す |
| **`Specs.AseqSliceConsWiRev.aseq_slice_wi_rev_call`** | `lo.step(up, sp).each_slice(k).with_index(1).reverse_each { \|s, i\| raise IndexError if i < m; t += s.length }` を `rescue IndexError` で囲むと `L - min L ((m - 1).toNat * k)` を返す（tests/programs/aseq_slice_cons_wi_rev.rb） |
| **`Specs.AseqSliceConsWiRev.aseq_cons_wi_rev_call`** | `lo.step(up, sp).each_cons(k).with_index(1).reverse_each { \|w, i\| break if i < m; t += w.length }` は `k * min S (S + 1 - m).toNat`（`S = L + 1 - k`）を返す |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/aseq_slice_cons_wi_rev.rb` を足した（CRuby と意味論の出力が一致する。
Spinel はコンパイル時に断る）。

## 信頼する基盤

変えていない。
