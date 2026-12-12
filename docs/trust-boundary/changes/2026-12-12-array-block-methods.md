# 配列のブロックをとるメソッドの続き

docs/decisions/2026-12-12-array-block-methods.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`arr_each_index_stopsE`** | 配列の `each_index`（`aryEachIndexE`）は、配列を書き換えないブロックに添字 0, 1, …, 長さ - 1 を順に渡して配列を返す。ブロックは `break` か例外で抜けてよい（`ChunkStopsE`。ArrayBlockLemmas.lean） |
| **`builtinEnumTarget_aryEachIndex`** | ブロックつきの `each_index` の呼び出し先 |
| **Specs/ArrayBlockPages.lean** | tests/programs/array_block_pages.rb の全体の出力 |

## 主張の変更

凍結した定理の主張は変えていない。既存の補題の主張も変えていない。

## 意味論の範囲

Array のブロックをとるメソッド（`aryBlockMethods`: `map!`・`collect!`・`select!`・`filter!`・`keep_if`・`reject!`・`delete_if`・
`each_index`・`sort_by!`、ブロックつきの `rindex`・`uniq!`・`min`・`max`、`bsearch`・`bsearch_index`・`combination`・`permutation`）。
テストプログラム tests/programs/array_block_pages.rb（定理の対象）と、ランダムな差分テスト harness/array_block_check.rb
（make check の array-block-check）。

## 信頼する基盤

`harness/ast.rb` の `BUILTIN_ENUM_SENDS` に `ARRAY_BLOCK_METHODS` を足した。
