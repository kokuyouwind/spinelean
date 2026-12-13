# 段階270: 配列・Range の each_with_index に each_with_object と each_cons を重ね、窓の書き換えを持ち越しつつ memo に書く

docs/decisions/2026-12-14-ewi-ewo-cons-carry-memo.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `ewo_enumr_chunkStopsETXM` | Enumerator に重ねた `each_with_object(g)` の Enumerator の `%each_pack` を、値の番地をその回の始まりで言う形（`ChunkStopsETXM`）で（`ewo_enumr_chunkStopsETXSG` の写し） |
| `ewoRFM_ewi_hashEwoCR` | `each_with_index` の値に重ねた `ewoRFM` の値は `hashEwoCR` を満たす |
| `arr_ewi_ewo_cons_chunkStopsETXSGV`・`range_ewi_ewo_cons_chunkStopsETXSGV` | `xs.each_with_index.each_with_object(g).each_cons(n)`・`(lo..up)…` の Enumerator の `%each_pack`（ブロックが窓の値の組の配列を書き換えて持ち越す形） |
| `Specs.EwiEwoConsCarryMemo.heldEwiPairCv_one` | 窓の先頭と2番目の値の中身（2番目の `[x, i]` はほかの値が持つ配列と違う番地） |
| `Specs.EwiEwoConsCarryMemo.arr_ewi_ewo_cons_carry_collect_call`・`range_ewi_ewo_cons_carry_acc_index_call`・`arr_ewi_ewo_cons_carry_any_collect_call` | tests/programs/ewi_ewo_cons_carry_memo.rb の3つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲。

## 主張の変更

変えていない。

## 意味論の範囲

変えていない。テストプログラム tests/programs/ewi_ewo_cons_carry_memo.rb を足した（CRuby・Spinel・意味論で一致）。

## 信頼する基盤

変わらない。
