# 配列・Range の each_cons・each_slice に番号を重ねた Enumerator の any?・all?・count の残りの組み合わせ

docs/decisions/2026-12-11-arr-range-slice-cons-wi-any-all.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.ArrRangeSliceConsWiAnyAll.arr_slice_wio_any_call`** | `a.each_slice(n).with_index(o).any? { \|s, i\| break i if s[0] > t; i == u }` の値は `breakPredVal`（`break` の値は番号 `o + j`） |
| **`Specs.ArrRangeSliceConsWiAnyAll.range_cons_wio_any_call`** | `(lo..hi).each_cons(n).with_index(o).any? { \|w, i\| break w[0] if w[0] > t; i == u }` の値は `breakPredVal` |
| **`Specs.ArrRangeSliceConsWiAnyAll.arr_slice_ewi_count_call`** | `a.each_slice(n).each_with_index.count { \|s, i\| break i if s[0] > t; s[0] < u }` の値は `breakCntVal` |
| **`Specs.ArrRangeSliceConsWiAnyAll.range_slice_ewi_all_call`** | `(lo..hi).each_slice(n).each_with_index.all? { \|s, i\| break s[0] if s[0] > t; i != u }` の値は `breakPredVal` |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

ない。既存の定理と定義は変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/arr_range_slice_cons_wi_any_all.rb` を足した。CRuby・Spinel・意味論の出力は一致する。

## 信頼する基盤

変わらない。
