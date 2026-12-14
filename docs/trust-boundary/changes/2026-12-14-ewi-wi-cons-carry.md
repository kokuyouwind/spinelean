# 段階271: 配列・Range の each_with_index に with_index と each_cons を重ね、窓の書き換えを持ち越す

docs/decisions/2026-12-14-ewi-wi-cons-carry.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `wi_enumr_chunkStopsETXM` | Enumerator に重ねた `with_index(off)` の Enumerator の `%each_pack` を、値の番地をその回の始まりで言う形（`ChunkStopsETXM`）で |
| `pairGCR_loc`・`pairGCR_pos`・`pairGCR_fp`・`heldPairGCR_at`・`consSRVF_pairGCR_set1` | 2番目が `i` で決まる版つきの値の関係 `pairGCR` の補題（`hashEwoCR` の補題の写し） |
| `wiRFM_ewi_pairGCR` | `each_with_index` の値に重ねた `wiRFM` の値は `pairGCR` を満たす |
| `arr_ewi_wi_cons_chunkStopsETXSGV`・`range_ewi_wi_cons_chunkStopsETXSGV` | `xs.each_with_index.with_index(off).each_cons(n)`・`(lo..up)…` の Enumerator の `%each_pack`（ブロックが窓の値の組の配列を書き換えて持ち越す形） |
| `Specs.EwiWiConsCarry.heldEwiWiCv_one` | 窓の先頭と2番目の値の中身（2番目の `[x, i]` はほかの値が持つ配列と違う番地） |
| `Specs.EwiWiConsCarry.arr_ewi_wi_cons_carry_count_call`・`range_ewi_wi_cons_carry_index_call`・`arr_ewi_wi_cons_carry_any_call` | tests/programs/ewi_wi_cons_carry.rb の3つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲。

## 主張の変更

変えていない。

## 意味論の範囲

変えていない。テストプログラム tests/programs/ewi_wi_cons_carry.rb を足した（CRuby と意味論で一致。固定した版の Spinel は受けつけない）。

## 信頼する基盤

変わらない。
