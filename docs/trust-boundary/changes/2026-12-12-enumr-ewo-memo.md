# Enumerator に重ねた each_with_object の Enumerator で memo を書き換える

docs/decisions/2026-12-12-enumr-ewo-memo.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `ewo_enumr_chunkStopsETXSG` | 中の Enumerator の `%each_pack` の約束から、その `each_with_object(memo)` の Enumerator の `%each_pack` の約束を出す |
| `ewo_enumr_chunkStopsE` | 上の `ChunkStopsE` の系 |
| `enumr_each_with_object_enumr` | `e.each_with_object(g)`（ブロックなし。`e` は Enumerator）が Enumerator を作る |
| `arr_slice_ewo_chunkStopsE`・`arr_cons_ewo_chunkStopsE`・`range_slice_ewo_chunkStopsE`・`range_cons_ewo_chunkStopsE` | 中が配列・Range の `each_slice(n)`・`each_cons(n)` の場合 |
| `builtinEnumTarget_enumrEwo`・`builtinEnumTarget_enumrEwoNB`・`ewoRF_mono` | 上の補題の部品 |
| `Specs.ArrRangeSliceConsEwoMemo.slice_collect_until_call` | 配列の `each_slice(k).each_with_object(m).any?` で memo に区切りの先頭を足していったときの足した数 |
| `Specs.ArrRangeSliceConsEwoMemo.cons_count_over_first_call` | 配列の `each_cons(2).each_with_object(m).count` で、ブロックが memo に足してから `w[0]` を読む形 |
| `Specs.ArrRangeSliceConsEwoMemo.range_slice_collect_index_call` | Range の `each_slice(k).each_with_object(m).find_index` で memo に区切りの先頭を足していったときの足した数 |
| `Specs.ArrRangeSliceConsEwoMemo.range_cons_find_call` | Range の `each_cons(2).each_with_object(m).find` が返す組 `[窓, memo]` と memo の中身 |
| `Specs.ArrRangeSliceConsEwoMemo.ewoRF_get`・`arrIndex_window_one`・`memoVals_succ`・`memoVals_snoc_zero` | 仕様の部品 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound`。

## 主張の変更

なし。

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない。
