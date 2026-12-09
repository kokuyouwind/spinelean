# 配列の each_slice の区切りで、内の each が値つきの break で抜ける形（要素は組でない）

docs/decisions/2026-12-10-arr-slice-break-val.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`elems_each_add_untilN`** | `ps.each { \|y\| break w if cond; t += ge }` の形。`pairs_each_add_untilG` の内のブロックの引数の名前を一般にした（`HashSliceConsDirectLemmas.lean`） |
| **`restore_name_set`** | `restore_kv_set` の名前を一般にした（`HashSliceConsEachLemmas.lean`） |
| **`Specs.ArrSliceBreakVal.arr_slice_break_neg_call`** | `a.each_slice(k) { \|s\| x = s.each { \|y\| break y * 2 if y < 0; t += y }; t += x if x.is_a?(Integer) }` は、区切りごとに、前から 0 以上で続く要素の和と、次の負の要素（あれば）の2倍を足したものの和を返す（`tests/programs/arr_slice_break_val.rb`）。外は `each_slice_stops`、内は `elems_each_add_untilN` |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`pairs_each_add_untilG` と `restore_kv_set` は主張を変えずに、それぞれ
`elems_each_add_untilN` と `restore_name_set` の系として証明し直した（一般化）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/arr_slice_break_val.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
