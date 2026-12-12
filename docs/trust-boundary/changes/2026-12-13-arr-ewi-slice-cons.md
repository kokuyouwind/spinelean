# 配列・Range の each_with_index の Enumerator に each_slice・each_cons を重ねる

docs/decisions/2026-12-13-arr-ewi-slice-cons.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `ewi_pack_stopsETXM`・`arr_ewi_pack_stopsETXM`・`range_ewi_pack_stopsETXM`（`ArrEwiSliceConsLemmas`） | `each_with_index` の Enumerator の `%each_pack` を `ChunkStopsETXM` で。渡す配列 `[x, i]` がその回の始まりより後ろにある |
| `ewiR_stabM`・`EnumObj.lt`・`arr_ewi_slice_chunkStopsETX`・`arr_ewi_cons_chunkStopsETX`・`range_ewi_slice_chunkStopsETX`・`range_ewi_cons_chunkStopsETX`・`heldArrEwi_at`・`heldArrEwiC_at`（`ArrEwiSliceConsLemmas`） | 配列・Range の `each_with_index.each_slice(n)`・`each_cons(n)` の Enumerator の `%each_pack` と、区切り・窓の中身 |
| `Specs.ArrRangeEwiSliceCons.arr_ewi_slice_any_call`・`arr_ewi_slice_find_call`・`arr_ewi_cons_count_up_call`・`range_ewi_cons_index_call`・`ArrEwiWinAt.stab` | tests/programs/arr_range_ewi_slice_cons.rb の4つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲（`ewiR_stabM`・`heldArrEwi_at`・`heldArrEwiC_at`・
`ArrEwiWinAt.stab` は `propext`・`Quot.sound` だけ）。

## 主張の変更

変えていない（新しい補題と定理を足しただけ）。

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない。
