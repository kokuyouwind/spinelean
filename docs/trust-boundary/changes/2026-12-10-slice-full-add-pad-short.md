# 段階196: each_slice を回し切ったあとの Hash と、k より短い配列を伸ばす each_slice の仕様

docs/decisions/2026-12-10-slice-full-add-pad-short.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.HashSliceSetBreakAdd.slice_set_break_add_min_call`** | キーが `0, 1, …, L - 1` の Hash で、`slice_set_break_add(h, k, m)` は `0 < k < 2^62` なら `M = min m (sliceLen L k)` を返し、前から `M` 個の区切りの最初のキーを書き換え（`cntV`）、キー `-1` に `M` を足す。`break` で抜けても回し切っても `each` の数は 0 に戻る |
| `Specs.HashSliceSetBreakAdd.slice_set_full_add_call` | 上の系で、`L ≤ m * k` のとき（回し切る）区切りの数 `sliceLen L k` を返す |
| `Specs.HashSliceSetBreakAdd.slice_set_break_add_call` | 主張は変えず、`slice_set_break_add_min_call` の系として証明し直した |
| `Specs.HashSliceSetBreakAdd.cntV_cap` | 要素が `k` 個より少ないとき、区切りの大きさを要素の数で言っても `k` で言っても書き換えは同じ |
| **`Specs.ArraySlicePadLast.pad_last_short_call`** | `2 ≤ L < k` の配列で `pad_last(xs, k)` は 2 を返し、配列は 0 を2つ足したものになる（`tests/programs/array_slice_pad_last.rb`） |
| `Specs.ArraySlicePadLast.sliceCap_of_lt` | 呼んだ時点の配列が `k` 個より少なければ、区切りの大きさはその長さ |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない（`slice_set_break_add_call` は系にしただけ）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_set_break_add.rb`・`array_slice_pad_last.rb` に例を足した。

## 信頼する基盤

変更なし。
