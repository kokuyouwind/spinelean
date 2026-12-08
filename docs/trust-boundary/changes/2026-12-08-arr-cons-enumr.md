# 配列から直接作った `each_cons` の Enumerator を一番内側にする

docs/decisions/2026-12-08-arr-cons-enumr.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`ConsInvV`**・**`cons_blk_runEF`** | `each_cons` の窓を組み立てるブロックの本体 `consBlkE` の1回ぶんを、本体を走らせた結果について言う形（`EnumrConsNextLemmas.lean`。`self` は任意の値）。`cons_blk_stepEF` はその系として証明し直した |
| **`cons_blk_stepB`** | 同じブロックを組み込みの `each` が呼ぶ形（`blockO`、`ArrConsEnumrLemmas.lean`） |
| **`arr_each_cons_stopsGEF`** | 配列の `each_cons(n) { ... }` は窓の新しい配列を順に渡す（`ChunkStopsE`、例外・`break` で抜けてよい） |
| **`arr_cons_pack_unfold`**・**`arr_cons_enumr_chunkStopsE`** | 配列の `each_cons(n)` の Enumerator の `%each_pack` も同じ窓を渡す |
| **`arr_cons_wi_reverse_each_stopsE`** | その `with_index(o)` の Enumerator の `reverse_each { ... }` は、後ろの窓から組 `[窓, 位置]` を渡す |
| **`Specs.ArrConsEnumr.arr_cons_wi_rev_call`** | `xs.each_cons(k).with_index(1).reverse_each { \|w, i\| break if i < m; t += w.length }` は `k * min S (S + 1 - m).toNat`（`S = L + 1 - k`）を返し、出力を変えない（tests/programs/arr_cons_enumr.rb） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`cons_blk_stepEF` は証明だけを `cons_blk_runEF` 経由に書き直した。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/arr_cons_enumr.rb` を足した（CRuby と意味論の出力が一致する。
Spinel はコンパイル時に断る）。

## 信頼する基盤

変えていない。
