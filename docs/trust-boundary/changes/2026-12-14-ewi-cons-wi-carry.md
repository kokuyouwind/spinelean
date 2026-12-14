# 段階273: 配列・Range の each_with_index.each_cons に with_index(o) を重ね、窓の書き換えを持ち越す

docs/decisions/2026-12-14-ewi-cons-wi-carry.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `wi_enumr_chunkStopsETXSGL` | Enumerator に重ねた `with_index(off)` の Enumerator の `%each_pack`。外の約束を組の配列を除いたヒープで言う形（`ewo_enumr_chunkStopsETXSGL` の `with_index` 版） |
| `arr_ewi_cons_wi_chunkStopsETXSGV`・`range_ewi_cons_wi_chunkStopsETXSGV` | `xs.each_with_index.each_cons(n).with_index(off)`・`(lo..up)…` の Enumerator の `%each_pack`（ブロックが窓の値の配列を書き換えて持ち越す形） |
| `Specs.EwiConsWiCarry.consSRV_carry` | 窓の2番目の値を書き換えたヒープの約束 |
| `Specs.EwiConsWiCarry.arr_ewi_cons_wi_carry_count_call`・`range_ewi_cons_wi_carry_index_call`・`arr_ewi_cons_wi_carry_any_call` | tests/programs/ewi_cons_wi_carry.rb の3つのメソッドの仕様 |

定義 `wiLRF` を足した。`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲。

## 主張の変更

変えていない。

## 意味論の範囲

変えていない。テストプログラム tests/programs/ewi_cons_wi_carry.rb を足した（CRuby と意味論で一致。固定した版の Spinel は受けつけない）。

## 信頼する基盤

変わらない。
