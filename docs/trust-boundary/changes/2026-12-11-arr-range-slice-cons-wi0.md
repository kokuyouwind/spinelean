# 配列と Range の each_cons・each_slice に引数なしの with_index を重ねた Enumerator

docs/decisions/2026-12-11-arr-range-slice-cons-wi0.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `eachConsRF_mono`・`eachSliceRF_mono` | 窓・区切りの値の関係はヒープの末尾に足しても保たれる（`RMono`） |
| **`arr_cons_wi_chunkStopsE`**・**`arr_slice_wi_chunkStopsE`** | 配列の `each_cons(n)`・`each_slice(n)` の Enumerator の `with_index(off)` の Enumerator の `%each_pack` は `i` 番目に組 `[窓・区切り, off + i]` を渡す（`ChunkStopsE`） |
| **`range_cons_wi_chunkStopsE`**・**`range_slice_wi_chunkStopsE`** | Range の同じ形 |
| `Specs.ArrRangeSliceConsWi0.wiR_get` | `with_index` の組 `[x0, x1]` の `x1` は番号 `off + i`、`x0` は中の Enumerator が渡す値 |
| **`Specs.ArrRangeSliceConsWi0.arr_cons_wi_any_call`** | `a.each_cons(n).with_index.any? { \|w, i\| break w[0] if w[0] > t; w[0] == i }` の値（`consAnyVal`） |
| **`Specs.ArrRangeSliceConsWi0.arr_slice_wi_index_call`** | `a.each_slice(n).with_index.find_index { \|s, i\| break nil if i > t; s[0] == i }` の値（`sliceIdxVal`） |
| **`Specs.ArrRangeSliceConsWi0.range_cons_wi_all_call`** | `(lo..hi).each_cons(n).with_index.all? { \|w, i\| break i if w[0] > t; i != u }` の値（`consAllVal`） |
| **`Specs.ArrRangeSliceConsWi0.range_slice_wi_count_call`** | `(lo..hi).each_slice(n).with_index.count { \|s, i\| break s[0] if s[0] > t; i < u }` の値（`sliceCntVal`） |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/arr_range_slice_cons_wi0.rb` を足した。CRuby・Spinel・意味論の出力は一致する。
