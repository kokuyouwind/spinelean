# 段階266: Hash の `each_with_object` に `each_cons` を重ねて、値の組の配列の書き換えを次の窓に持ち越す

docs/decisions/2026-12-13-hash-ewo-cons-carry.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `headArrs`・`hashEwoCR`・`hashEwoCR_loc`・`hashEwoCR_pos`・`hashEwoCR_fp`・`hashEwoCR_of_hashEwoR`・`heldHashEwoCR_at`・`consSRVF_hashEwoCR_set1`（`HashEwoConsCarryLemmas`） | 値の配列とその先頭の要素の配列の番地、版つきの Hash の `each_with_object(g)` の値、窓の2番目の値の組の配列だけを書き換えたときの `consSRVF` |
| **`hash_ewo_cons_chunkStopsETXSGV`**（`HashEwoConsCarryLemmas`） | Hash の `each_with_object(g).each_cons(n)` の Enumerator の `%each_pack` を版つきで |
| `Specs.HashEwoConsCarry.hash_ewo_cons_carry_count_call`・`hash_ewo_cons_carry_index_call`・`hash_ewo_cons_carry_any_call`・`heldPairCv_one` | tests/programs/hash_ewo_cons_carry.rb の3つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲。

## 主張の変更

変えていない。

## 意味論の範囲

変えていない。テストプログラム tests/programs/hash_ewo_cons_carry.rb を足した（CRuby・Spinel・意味論で一致）。

## 信頼する基盤

変わらない。
