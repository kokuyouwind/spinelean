# 配列の each_cons と Range の each_slice の窓・区切りで、内の each が値つきの break で抜ける形

docs/decisions/2026-12-10-arr-cons-break-val.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.ArrConsBreakVal.arr_cons_break_neg_call`** | `a.each_cons(k) { \|w\| x = w.each { \|y\| break y * 2 if y < 0; t += y }; t += x if x.is_a?(Integer) }` は、窓ごとに、前から 0 以上で続く要素の和と、次の負の要素（あれば）の2倍を足したものの和を返す（`tests/programs/arr_cons_break_val.rb`）。外は `arr_each_cons_stopsGEF`、内は `elems_each_add_untilN` |
| **`Specs.ArrConsBreakVal.range_slice_break_neg_call`** | `(lo..hi).each_slice(k) { \|s\| ... }`（内は同じ）は、区切りごとに同じものを足した和を返す。外は `range_each_slice_stopsGEF` |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/arr_cons_break_val.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
