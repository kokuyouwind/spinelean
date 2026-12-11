# 配列・Range の each_cons・each_slice に番号を重ねた Enumerator の残りの組み合わせと、all?・any?・none?・count の値の定義の整理

docs/decisions/2026-12-11-arr-range-slice-cons-wi-none-all.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.ArrRangeSliceConsWiNoneAll.arr_slice_wio_none_call`** | `a.each_slice(n).with_index(o).none? { \|s, i\| break i if s[0] > t; i == u }` の値は `breakPredVal`（`break` の値は番号 `o + j`） |
| **`Specs.ArrRangeSliceConsWiNoneAll.range_slice_wio_none_call`** | `(lo..hi).each_slice(n).with_index(o).none? { \|s, i\| break s[0] if s[0] > t; i == u }` の値は `breakPredVal` |
| **`Specs.ArrRangeSliceConsWiNoneAll.arr_cons_ewi_count_call`** | `a.each_cons(n).each_with_index.count { \|w, i\| break i if w[0] > t; w[0] < u }` の値は `breakCntVal` |
| **`Specs.ArrRangeSliceConsWiNoneAll.arr_cons_wio_all_call`** | `a.each_cons(n).with_index(o).all? { \|w, i\| break w[0] if w[0] > t; i != u }` の値は `breakPredVal` |
| `Specs.EnumrAllNoneBreak.breakPredVal`・`breakPredVal_none`・`breakPredVal_hit`・`breakPredVal_brk` | `all?`・`any?`・`none?` を `break v if brk; …` で抜ける仕様の値と、その3つの場合の等式 |
| `Specs.ArrHashSliceConsCountIndexBreak.breakCntVal` | `count` を `break v if brk; hit` で抜ける仕様の値 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の一部だけ。

## 主張の変更

弱める変更はない。凍結した主張は変えていない。次の27個の仕様の主張で、消した値の定義を、等しい `breakPredVal`・`breakCntVal` の式に
書き換えた（同値。消した定義の式と新しい式が、すべての引数で等しいことを Lean で確かめた）:

| 定理 | 消した定義 | 新しい定義 |
| --- | --- | --- |
| `Specs.EnumrAllNoneBreak.ewi_all_below_call` | `allBelowVal` | `breakPredVal` |
| `Specs.EnumrAllNoneBreak.wi_none_fixed_call` | `wiNoneVal` | `breakPredVal` |
| `Specs.RangeAllNoneBreak.range_ewi_all_ne_call` | `ewiAllNeVal` | `breakPredVal` |
| `Specs.RangeAllNoneBreak.range_wi_none_eq_call` | `wiNoneEqVal` | `breakPredVal` |
| `Specs.RangeSliceConsAllNoneBreak.range_slice_all_ne_call` | `sliceAllNeVal` | `breakPredVal` |
| `Specs.RangeSliceConsAllNoneBreak.range_cons_none_eq_call` | `consNoneEqVal` | `breakPredVal` |
| `Specs.RangeSliceConsAnyFindBreak.range_cons_any_eq_call` | `consAnyEqVal` | `breakPredVal` |
| `Specs.ArrHashSliceConsAllNoneBreak.arr_cons_all_lt_call` | `gtBrkVal` | `breakPredVal` |
| `Specs.ArrHashSliceConsAllNoneBreak.arr_slice_none_eq_call` | `gtBrkVal` | `breakPredVal` |
| `Specs.ArrHashSliceConsAllNoneBreak.hash_slice_none_break_add_call` | `negNilVal` | `breakPredVal` |
| `Specs.ArrHashSliceConsAllNoneBreak.hash_cons_all_break_add_call` | `negNilVal` | `breakPredVal` |
| `Specs.ArrHashSliceConsAnyBreak.arr_cons_any_eq_call` | `gtEqVal` | `breakPredVal` |
| `Specs.ArrHashSliceConsAnyBreak.arr_slice_any_eq_call` | `gtEqVal` | `breakPredVal` |
| `Specs.ArrHashSliceConsAnyBreak.hash_cons_any_break_add_call` | `negEqVal` | `breakPredVal` |
| `Specs.ArrHashSliceConsCountIndexBreak.arr_slice_count_lt_call` | `gtCntVal` | `breakCntVal` |
| `Specs.ArrHashSliceConsCountIndexBreak.hash_slice_any_break_add_call` | `negNilAnyVal` | `breakPredVal` |
| `Specs.ArrHashSliceConsCountIndexBreak.hash_cons_count_break_add_call` | `negCntVal` | `breakCntVal` |
| `Specs.ArrRangeSliceConsWi0.arr_cons_wi_any_call` | `consAnyVal` | `breakPredVal` |
| `Specs.ArrRangeSliceConsWi0.range_cons_wi_all_call` | `consAllVal` | `breakPredVal` |
| `Specs.ArrRangeSliceConsWi0.range_slice_wi_count_call` | `sliceCntVal` | `breakCntVal` |
| `Specs.ArrRangeSliceConsWiOff.arr_cons_wio_any_call` | `consAnyVal` | `breakPredVal` |
| `Specs.ArrRangeSliceConsWiOff.range_cons_ewi_all_call` | `consAllVal` | `breakPredVal` |
| `Specs.ArrRangeSliceConsWiOff.range_slice_wio_count_call` | `sliceCntVal` | `breakCntVal` |
| `Specs.ArrRangeSliceConsWiCountNone.arr_cons_wio_count_call` | `consCntVal` | `breakCntVal` |
| `Specs.ArrRangeSliceConsWiCountNone.arr_slice_ewi_none_call` | `sliceNoneVal` | `breakPredVal` |
| `Specs.ArrRangeSliceConsWiCountNone.range_cons_wio_none_call` | `consNoneVal` | `breakPredVal` |
| `Specs.ArrRangeSliceConsWiCountNone.range_cons_ewi_count_call` | `consEwiCntVal` | `breakCntVal` |

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/arr_range_slice_cons_wi_none_all.rb` を足した。CRuby・Spinel・意味論の出力は一致する。

## 信頼する基盤

変わらない。
