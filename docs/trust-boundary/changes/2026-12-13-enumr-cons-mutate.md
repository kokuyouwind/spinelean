# 段階261: 窓の配列をブロックが書き換える `each_cons`

docs/decisions/2026-12-13-enumr-cons-mutate.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `consSR`・`consSR_set`・`consSR_refl`・`heapUpd_of_consSR`・`heldConsLR`・`rin_take_upd`（`EnumrConsMutateLemmas`） | 窓の回の約束（`L` 以上でヒープの最後の番地より前は変わらない）と、その補題 |
| **`enumr_each_cons_stopsETXSG`**（`EnumrConsMutateLemmas`） | 中の `%each_pack` が `ChunkStopsETXM` なら、Enumerator の `each_cons(n) { ... }` は `ChunkStopsETXSG`（`SR` は `consSR`）。利用者のブロックは窓の配列とそれより後ろを書き換えてよい |
| `enumr_cons_enumr_chunkStopsETXSG`・`hashEwoR_loc`・`hash_ewo_cons_chunkStopsETXSG` | それを Enumerator にした形と、`h.each_with_object(g).each_cons(n)` |
| `Specs.HashEwoConsMutate.hash_ewo_cons_last_any_call`・`hash_ewo_cons_dup_count_call`・`hash_ewo_cons_second_index_call`・`hash_ewo_cons_dup_find_call`・`heldEwoC_not_pair`・`HashConsDupAt.stab` | tests/programs/hash_ewo_cons_mutate.rb の4つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲。

## 主張の変更

凍結した主張は変えていない。既存の補題の主張は強めただけ（`hY` の前提を足し、`hY` に求める結論を緩めた）。

- `cons_blk_runEFHM`・`cons_blk_stepEQH`: `hY` の前提 `∃ q, v = .ref "Array" q ∧ h.length ≤ q` に `∧ q + 1 = s1.heap.length` を足し、
  `hY` の成功の結論 `HeapUpd Wu s1.heap s'.heap` を `HeapUpd (fun p => Wu p ∨ s1.heap.length ≤ p + 1) s1.heap s'.heap` にした。
  前の主張は、`hY` の結論を `.mono` で広げれば従う

呼んでいた補題（`cons_blk_runEFHN`・`enumr_each_cons_stopsETXM`）は、渡す `hY` を `.mono` で合わせただけ。

## 意味論の範囲

変えていない。テストプログラム tests/programs/hash_ewo_cons_mutate.rb を足した（CRuby・Spinel・意味論で一致）。

## 信頼する基盤

変わらない。
