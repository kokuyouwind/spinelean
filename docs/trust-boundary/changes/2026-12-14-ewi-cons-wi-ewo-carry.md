# 段階274: 配列・Range の each_with_index.each_cons に with_index(o) と each_with_object(m) を重ね、窓の書き換えを持ち越す

docs/decisions/2026-12-14-ewi-cons-wi-ewo-carry.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `consSRV_set_of_dropLast2` | 最後の2つの番地を除いたヒープの `consSRV` を、2つを残したヒープの書き換えに移す |
| `arr_ewi_cons_wi_ewo_chunkStopsETXSGV`・`range_ewi_cons_wi_ewo_chunkStopsETXSGV` | `xs.each_with_index.each_cons(n).with_index(off).each_with_object(g)`・`(lo..up)…` の Enumerator の `%each_pack`（ブロックが窓の値の配列を書き換えて持ち越す形。外の約束は2つの組を除いたヒープで言う） |
| `Specs.EwiConsWiEwoCarry.consSRV_carry_memo2` | 窓の2番目の値と memo を書き換えたヒープの約束（2つの組を除いたヒープから見る） |
| `Specs.EwiConsWiEwoCarry.arr_ewi_cons_wi_ewo_carry_collect_call`・`range_ewi_cons_wi_ewo_carry_acc_index_call`・`arr_ewi_cons_wi_ewo_carry_any_collect_call` | tests/programs/ewi_cons_wi_ewo_carry.rb の3つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲。

## 主張の変更

変えていない。

## 意味論の範囲

変えていない。テストプログラム tests/programs/ewi_cons_wi_ewo_carry.rb を足した（CRuby と意味論で一致。固定した版の Spinel は受けつけない）。

## 信頼する基盤

変わらない。
