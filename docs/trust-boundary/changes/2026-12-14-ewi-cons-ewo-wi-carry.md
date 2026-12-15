# 段階275: 配列・Range の each_with_index.each_cons に each_with_object(m) と with_index(o) をこの順に重ね、窓の書き換えを持ち越す

docs/decisions/2026-12-14-ewi-cons-ewo-wi-carry.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `arr_ewi_cons_ewo_wi_chunkStopsETXSGV`・`range_ewi_cons_ewo_wi_chunkStopsETXSGV` | `xs.each_with_index.each_cons(n).each_with_object(g).with_index(off)`・`(lo..up)…` の Enumerator の `%each_pack`（ブロックが窓の値の配列を書き換えて持ち越す形。外の約束は2つの組を除いたヒープで言う） |
| `Specs.EwiConsEwoWiCarry.arr_ewi_cons_ewo_wi_carry_collect_call`・`range_ewi_cons_ewo_wi_carry_acc_index_call`・`arr_ewi_cons_ewo_wi_carry_any_collect_call` | tests/programs/ewi_cons_ewo_wi_carry.rb の3つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲。

## 主張の変更

変えていない。

## 意味論の範囲

変えていない。テストプログラム tests/programs/ewi_cons_ewo_wi_carry.rb を足した（CRuby と意味論で一致。固定した版の Spinel は受けつけない）。

## 信頼する基盤

変わらない。
