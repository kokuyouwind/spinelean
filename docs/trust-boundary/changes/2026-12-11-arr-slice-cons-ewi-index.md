# 配列の each_cons・each_slice に with_index(off)・each_with_index を重ねた Enumerator の find_index と、find_index の値の定義の整理

docs/decisions/2026-12-11-arr-slice-cons-ewi-index.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.ArrSliceConsEwiIndex.arr_cons_wio_index_call`** | `a.each_cons(n).with_index(o).find_index { \|w, i\| break nil if w[0] > t; i >= u }` の値は `breakIdxVal`（止まるのは先頭 `vf j` が `t` より大きいか番号 `o + j` が `u` 以上） |
| **`Specs.ArrSliceConsEwiIndex.arr_cons_ewi_index_call`** | `a.each_cons(n).each_with_index.find_index { \|w, i\| break nil if i > t; w[0] == u }` の値は `breakIdxVal` |
| **`Specs.ArrSliceConsEwiIndex.arr_slice_ewi_index_call`** | `a.each_slice(n).each_with_index.find_index { \|s, i\| break nil if s[0] > t; i == u }` の値は `breakIdxVal` |
| `Specs.EnumrAllNoneBreak.breakIdxVal`・`breakIdxVal_none`・`breakIdxVal_hit`・`breakIdxVal_brk` | `Specs.RangeSliceConsWiOffIndex` から移した。`break` に渡す値 `bv`（既定は nil）を引数にした |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の一部だけ。

## 主張の変更

弱める変更はない。凍結した主張は変えていない。次の7つの仕様の主張で、消した値の定義を、等しい `breakIdxVal` の式に書き換えた
（同値。古い定義の式と等しいことは `simp [breakIdxVal]` で確かめた）:

| 定理 | 消した定義 |
| --- | --- |
| `Specs.RangeEwiFindIndexBreak.range_cons_index_eq_call` | `consIdxVal` |
| `Specs.RangeEwiFindIndexBreak.range_slice_index_eq_call` | `sliceIdxVal` |
| `Specs.RangeEwiFindIndexBreak.ewi_index_at_least_call` | `atLeastVal` |
| `Specs.RangeEwiFindIndexBreak.range_wi_index_eq_call` | `wiIdxVal` |
| `Specs.ArrRangeSliceConsWiOffFind.arr_slice_wio_index_call` | `sliceIdxValO` |
| `Specs.ArrHashSliceConsCountIndexBreak.arr_cons_index_eq_call` | `gtIdxVal` |
| `Specs.ArrRangeSliceConsWi0.arr_slice_wi_index_call` | `sliceIdxVal` |

`Specs.RangeSliceConsWiOffIndex` の4つの仕様は、`breakIdxVal` に既定の引数が付いた（値は同じ）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/arr_slice_cons_ewi_index.rb` を足した。CRuby・Spinel・意味論の出力は一致する。

## 信頼する基盤

変わらない。
