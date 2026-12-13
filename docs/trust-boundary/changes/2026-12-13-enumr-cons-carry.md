# 段階264: `each_cons` で窓の2番目より後ろの値をブロックが書き換えて次の窓に持ち越す

docs/decisions/2026-12-13-enumr-cons-carry.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `consWin`・`consSRV`・`heldConsLRV`・`consSRV_of_le`・`heapUpd_of_consSRV`・`getLast_of_arrGet`・`consWin_win`・`ConsInvV.mono`・`ConsInvV.prefix`（`EnumrConsCarryLemmas`） | 窓の中の値の番地、版つきの値の関係で言う窓の回の約束と窓 |
| **`enumr_each_cons_stopsETXSGV`**（`EnumrConsCarryLemmas`） | 中の `%each_pack` が版つきの値を渡すなら、`each_cons(n) { ... }` は `ChunkStopsETXSG`（`SR` は `consSRV`） |
| `ewiCR`・`ewiCR_loc`・`ewiCR_pos`・`ewiCR_of_ewiR`・`heldEwiCR_at`・`consSRV_ewiCR_set1`（`ArrEwiConsCarryLemmas`） | 版つきの `each_with_index` の値と、窓の2番目の値だけを書き換えたときの `consSRV` |
| **`arr_ewi_cons_chunkStopsETXSGV`**・**`range_ewi_cons_chunkStopsETXSGV`**（`ArrEwiConsCarryLemmas`） | 配列・Range の `each_with_index.each_cons(n)` の Enumerator の `%each_pack` を版つきで |
| `Specs.EwiConsCarry.arr_ewi_cons_carry_count_call`・`range_ewi_cons_carry_index_call`・`arr_ewi_cons_carry_any_call`・`preSum`・`carryCv`・`heldEwiCR_one` ほか | tests/programs/ewi_cons_carry.rb の3つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲。

## 主張の変更

凍結した定理も、これまでの補題も変えていない（新しい補題を足しただけ）。

## 意味論の範囲

変えていない。テストプログラム tests/programs/ewi_cons_carry.rb を足した（CRuby と意味論で一致。固定した版の Spinel は受けつけない）。

## 信頼する基盤

変わらない。
