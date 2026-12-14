# 段階272: 配列・Range の each_with_index.each_cons に each_with_object を重ね、窓の書き換えを持ち越す

docs/decisions/2026-12-14-ewi-cons-ewo-carry.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `ewo_enumr_chunkStopsETXSGL` | Enumerator に重ねた `each_with_object(g)` の Enumerator の `%each_pack`。外の約束を組の配列を除いたヒープで言う形（`ewo_enumr_chunkStopsETXSG` の写し） |
| `ewoLRF_get`・`arrGet_of_dropLast`・`consSRV_append_right`・`consSRV_set_of_dropLast` | 組の配列を除いたヒープの事実を元のヒープに移す |
| `arr_ewi_cons_ewo_chunkStopsETXSGV`・`range_ewi_cons_ewo_chunkStopsETXSGV` | `xs.each_with_index.each_cons(n).each_with_object(g)`・`(lo..up)…` の Enumerator の `%each_pack`（ブロックが窓の値の配列を書き換えて持ち越す形） |
| `Specs.EwiConsEwoCarry.consSRV_carry_memo` | 窓の2番目の値と memo を書き換えたヒープの約束 |
| `Specs.EwiConsEwoCarry.arr_ewi_cons_ewo_carry_collect_call`・`range_ewi_cons_ewo_carry_acc_index_call`・`arr_ewi_cons_ewo_carry_any_collect_call` | tests/programs/ewi_cons_ewo_carry.rb の3つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲。

## 主張の変更

変えていない。

## 意味論の範囲

変えていない。テストプログラム tests/programs/ewi_cons_ewo_carry.rb を足した（CRuby と意味論で一致。固定した版の Spinel は受けつけない）。

## 信頼する基盤

変わらない。
