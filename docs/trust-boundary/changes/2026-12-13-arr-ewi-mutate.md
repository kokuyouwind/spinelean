# 段階262: 配列・Range の `each_with_index` に重ねた `each_cons`・`each_slice` で、ブロックが窓・区切りを書き換える

docs/decisions/2026-12-13-arr-ewi-mutate.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `ewiR_loc`（`ArrEwiConsMutateLemmas`） | `ewiR ys M` は、ヒープの `M` 以上・長さ未満の番地だけで決まる |
| **`arr_ewi_cons_chunkStopsETXSG`**・**`range_ewi_cons_chunkStopsETXSG`**（`ArrEwiConsMutateLemmas`） | 配列・Range の `each_with_index.each_cons(n)` の Enumerator の `%each_pack` を `ChunkStopsETXSG`（`SR` は `consSR`）で。利用者のブロックは窓の配列とそれより後ろを書き換えてよい |
| `Specs.ArrRangeEwiMutate.arr_ewi_cons_last_any_call`・`range_ewi_cons_dup_count_call`・`arr_ewi_slice_double_count_call`・`range_ewi_slice_last_index_call`・`heldArrEwiC_not_pair`・`heldArrEwi_not_pair` | tests/programs/arr_range_ewi_mutate.rb の4つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲（`ewiR_loc`・`heldArrEwiC_not_pair`・`heldArrEwi_not_pair` は
`propext` だけ）。

## 主張の変更

変えていない（新しい補題と定理を足しただけ）。

## 意味論の範囲

変えていない。テストプログラム tests/programs/arr_range_ewi_mutate.rb を足した（CRuby と意味論で一致。固定した版の Spinel は受けつけない）。

## 信頼する基盤

変わらない。
