# 段階265: `each_cons` で Hash の値の組の配列をブロックが書き換えて次の窓に持ち越す

docs/decisions/2026-12-13-hash-cons-pair-carry.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `consWinF`・`consSRVF`・`consSRV_eq_F`・`consSRVF_of_le`・`heapUpd_of_consSRVF`・`consWinF_win`（`EnumrConsCarryLemmas`） | 書き換えてよい番地を値が持つ番地 `Fv` に広げた窓の回の約束 |
| **`enumr_each_cons_stopsETXSGVF`**（`EnumrConsCarryLemmas`） | `enumr_each_cons_stopsETXSGV` の一般化（`SR` が `consSRVF Fv`、前提 `hfp` を足した） |
| `pairArrs`・`hashEwiCR`・`arrGet_take_of_lt`・`arrGet_of_take`・`hashEwiCR_loc`・`hashEwiCR_pos`・`hashEwiCR_fp`・`hashEwiCR_of_hashEwiR`・`heldHashEwiCR_at`・`consSRVF_hashEwiCR_set1`（`HashEwiConsCarryLemmas`） | 値が持つ配列の番地、版つきの Hash の `each_with_index` の値、窓の2番目の値の組の配列だけを書き換えたときの `consSRVF` |
| **`hash_ewi_cons_chunkStopsETXSGV`**（`HashEwiConsCarryLemmas`） | Hash の `each_with_index.each_cons(n)` の Enumerator の `%each_pack` を版つきで |
| `Specs.HashEwiConsCarry.hash_ewi_cons_carry_count_call`・`hash_ewi_cons_carry_index_call`・`hash_ewi_cons_carry_any_call`・`pairCv`・`heldPairCv_one` | tests/programs/hash_ewi_cons_carry.rb の3つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲。

## 主張の変更

凍結した定理は変えていない。`enumr_each_cons_stopsETXSGV` は、証明を一般化した `enumr_each_cons_stopsETXSGVF` の系に置き換えた（主張は同じ）。

## 意味論の範囲

変えていない。テストプログラム tests/programs/hash_ewi_cons_carry.rb を足した（CRuby と意味論で一致。固定した版の Spinel は受けつけない）。

## 信頼する基盤

変わらない。
