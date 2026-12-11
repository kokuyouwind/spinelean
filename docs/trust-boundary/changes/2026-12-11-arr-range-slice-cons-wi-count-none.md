# 配列・Range の each_cons・each_slice に with_index(off)・each_with_index を重ねた Enumerator の count・none?

docs/decisions/2026-12-11-arr-range-slice-cons-wi-count-none.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.ArrRangeSliceConsWiCountNone.arr_cons_wio_count_call`** | `a.each_cons(n).with_index(o).count { \|w, i\| break w[0] if w[0] > t; i < u }` の値は `consCntVal`（先頭が `t` より大きい窓がなければ番号 `o + j` が `u` より小さい窓の数、あればその先頭） |
| **`Specs.ArrRangeSliceConsWiCountNone.arr_slice_ewi_none_call`** | `a.each_slice(n).each_with_index.none? { \|s, i\| break i if s[0] > t; i == u }` の値は `sliceNoneVal` |
| **`Specs.ArrRangeSliceConsWiCountNone.range_cons_wio_none_call`** | `(lo..hi).each_cons(n).with_index(o).none? { \|w, i\| break w[0] if w[0] > t; i == u }` の値は `consNoneVal` |
| **`Specs.ArrRangeSliceConsWiCountNone.range_cons_ewi_count_call`** | `(lo..hi).each_cons(n).each_with_index.count { \|w, i\| break i if w[0] > t; w[0] < u }` の値は `consEwiCntVal` |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の一部だけ。

## 主張の変更

ない。凍結した主張も既存の仕様の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/arr_range_slice_cons_wi_count_none.rb` を足した。CRuby・Spinel・意味論の出力は一致する。

## 信頼する基盤

変わらない。
