# all?・any?・none?・count の値の証明を等式 _none・_hit・_brk で短くする

docs/decisions/2026-12-12-break-val-eqs.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.ArrHashSliceConsCountIndexBreak.breakCntVal_none`・`breakCntVal_brk` | `breakCntVal` の2つの場合の等式（`brk` が一度も真にならなければ `hit` の数、最初に真になる位置 `i` で `bv i`） |

12 個の Specs のファイル（`EnumrAllNoneBreak`・`RangeAllNoneBreak`・`RangeSliceConsAllNoneBreak`・`RangeSliceConsAnyFindBreak`・
`ArrHashSliceConsAllNoneBreak`・`ArrHashSliceConsAnyBreak`・`ArrHashSliceConsCountIndexBreak`・`ArrRangeSliceConsWi0`・`ArrRangeSliceConsWiOff`・
`ArrRangeSliceConsWiCountNone`・`ArrRangeSliceConsWiNoneAll`・`ArrRangeSliceConsWiAnyAll`）の証明で、値の等式 `have hval` 75 個を
`breakPredVal_none`・`_hit`・`_brk`、`breakCntVal_none`・`_brk` の `rw` にした。

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の一部だけ。

## 主張の変更

変えていない。証明だけの書き換えで、`scripts/statement-diff.sh`（基準は origin/main）で既存の全定数の型と定義が変わっていないことを確かめた。

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない。
