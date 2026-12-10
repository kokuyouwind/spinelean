# 段階195: 配列の each_slice で満ちていない最後の区切りが受け手を伸ばす補題と仕様

docs/decisions/2026-12-10-array-slice-pad-last.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`sliceLoop_growL`・`eachSliceO_growL`** | ブロックが受け手の配列を書き換える `each_slice` の繰り返しを、満ちていない最後の区切りまで言う形。最後の区切りのブロックが配列を伸ばしても、そこで終わって受け手を返す（`ArrSliceGrowLemmas`） |
| `sliceLoop_grow`・`eachSliceO_grow` | `sliceLoop_growL`・`eachSliceO_growL` の `P := I N` の系として証明し直した（主張は変えない） |
| **`Specs.ArraySlicePadLast.pad_last_call`** | 要素が `k` 個以上の配列で、`pad_last(xs, k)`（`xs.each_slice(k) { \|s\| c += 1; xs << 0 if s.length < k }` のあと `c`）は区切りの数 `sliceLen L k` を返し、配列は `L` が `k` で割り切れればそのまま、割り切れなければ 0 を1つ足したもの（`padZ`）になる（`tests/programs/array_slice_pad_last.rb`） |
| `Specs.ArraySlicePadLast.sliceCap_of_le`・`arr_length_run` | 仕様の補題（要素が `k` 個以上なら区切りの大きさは `k`、配列の `length`） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`sliceLoop_growL`・`eachSliceO_growL` は既存の2つを系として含む一般化。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/array_slice_pad_last.rb` を足した（CRuby と意味論が一致。Spinel は区切りの
大きさを抑えないので、要素が `k` 個より少ない例で違う。`# spinel-bug: reports/2026-12-10-array-slice-grow.md`）。

## 信頼する基盤

変更なし。
