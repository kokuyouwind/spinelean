# Hash の each_slice に with_index を重ねた all?・none?・find_index・find で、ブロックが受け手の Hash の値を書き換える形

docs/decisions/2026-12-11-hash-slice-wi-rewrite.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.HashSliceWiRewrite.carry_wi_all_call`** | キーが `0…L-1`・値が `g j` の Hash で `carry_wi_all(h, K)`（`0 < K`）は、`sliceLen L K` 個の区切りのどれでも書き換えたあとの最初の組の値 `g 0` が番号 `1 + i` より小さければ true、そうでなければ false（`carAll`） |
| **`Specs.HashSliceWiRewrite.carry_wi_none_call`** | 同じ Hash で `carry_wi_none(h, K)` は、`g 0 < 1 + i` の区切りがなければ true、あれば false |
| **`Specs.HashSliceWiRewrite.carry_wi_find_index_call`** | 同じ Hash で `carry_wi_find_index(h, K)` は、`g 0 < 1 + i` の最初の区切りの位置を返し、Hash は `i + 1` 個の区切りの書き換えを終えたもの（見つからなければ nil で、Hash はどの区切りの最初の組も `g 0`）。動いている `each` の数は 0 に戻る |
| **`Specs.HashSliceWiRewrite.carry_wi_find_call`** | 同じ Hash で `carry_wi_find(h, K)` は、その最初の区切りと番号の組 `[区切り, 1 + i]`（`wiR`）を返す（見つからなければ nil）。Hash の値は `carry_wi_find_index_call` と同じ |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_wi_rewrite.rb` を足した。CRuby と意味論は一致し、Spinel は
回す前の値のまま区切りを作る差（下書き reports/2026-12-10-hash-slice-cons-stale-values.md）で出力が違う。
