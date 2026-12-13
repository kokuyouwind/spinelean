# Array のメソッドの続き

docs/decisions/2026-12-13-array-rest.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`arySortBlockO_congr`・`arySortBlockO_eventually`** | ブロックつきの `sort`・`sort!` の結果は、ブロックが（fuel 切れでなければ）同じなら同じ。下に `blkCmpO_*`・`blkCmpRowO_*`・`blkCmpTableO_*`（DenoteProof.lean） |
| **Specs/ArrayRest.lean** | tests/programs/array_rest.rb の全体の出力 |

## 主張の変更

変えていない。`blockSendO` に `sort`・`sort!` の場合を足したので、`blockSendO_congr`・`blockSendO_eventually` の証明に上の補題を足した（証明だけ）。
Array の表が大きくなったので、Specs/EnumStopIter.lean の `pair_diffs_call` に `set_option maxRecDepth 4000 in` を足した（証明だけ）。
`rangeOneM`・`rangeGrepM`・`rangeEachEntryM` はクラスを引数にとる `enumOneM`・`enumGrepM`・`enumEachEntryM` にした（Range の値は同じ）。

## 意味論の範囲

Array の `===`・`one?`（ブロック・パターン）・`grep`・`grep_v`・`each_entry`・位置つきの `fill`・ブロックつきの `fill`・`rfind`・
`fetch_values`（ブロックなし）・ブロックつきの `sort`・`sort!`・`dup`。
テストプログラム tests/programs/array_rest.rb（定理の対象）と、Spinel との差の回帰 array_fill_block_spinel_bugs.rb・
array_fill_grow_spinel_bugs.rb、ランダムな差分テスト harness/array_rest_check.rb（make check の array-rest-check）。

## 信頼する基盤

`harness/ast.rb` の `BUILTIN_ENUM_SENDS` に `rfind`・`fill`・`sort!` を足した（`ARRAY_REST_METHODS`）。
