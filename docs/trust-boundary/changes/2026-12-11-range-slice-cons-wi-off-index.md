# Range の each_cons・each_slice に with_index(off)・each_with_index を重ねた Enumerator の find_index

docs/decisions/2026-12-11-range-slice-cons-wi-off-index.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.RangeSliceConsWiOffIndex.range_cons_wio_index_call`** | `(lo..hi).each_cons(n).with_index(o).find_index { \|w, i\| break nil if w[0] > t; i >= u }` の値は `breakIdxVal`（止まるのは先頭 `lo + j` が `t` より大きいか番号 `o + j` が `u` 以上） |
| **`Specs.RangeSliceConsWiOffIndex.range_slice_wio_index_call`** | `(lo..hi).each_slice(n).with_index(o).find_index { \|s, i\| break nil if i > t; s[0] >= u }` の値は `breakIdxVal`（止まるのは番号 `o + j` が `t` より大きいか先頭が `u` 以上） |
| **`Specs.RangeSliceConsWiOffIndex.range_cons_ewi_index_call`** | `(lo..hi).each_cons(n).each_with_index.find_index { \|w, i\| break nil if i > t; w[0] == u }` の値は `breakIdxVal` |
| **`Specs.RangeSliceConsWiOffIndex.range_slice_ewi_index_call`** | `(lo..hi).each_slice(n).each_with_index.find_index { \|s, i\| break nil if s[0] > t; i == u }` の値は `breakIdxVal` |
| `Specs.RangeSliceConsWiOffIndex.breakIdxVal_none`・`breakIdxVal_hit`・`breakIdxVal_brk` | `break nil if brk; hit` の形の `find_index` の値の場合ごとの等式 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の一部だけ。

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/range_slice_cons_wi_off_index.rb` を足した。CRuby・Spinel・意味論の出力は一致する。

## 信頼する基盤

変わらない。
