# Hash の Enumerable のメソッドの続きと、Hash が自分で定義するブロックつきのメソッド

docs/decisions/2026-12-13-hash-enum-methods.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **Specs/HashEnumMethods.lean** | tests/programs/hash_enum_methods.rb の全体の出力（`program_output`。`drop`・`one?`・`grep`・`grep_v`・`min`・`max`・`each_key`・`each_value`・`transform_values`・`transform_keys`・`transform_values!`・`transform_keys!`・`each_entry`） |

## 主張の変更

変えていない。Integer の Range の `rangeDropM`・`rangeOneM`・`rangeGrepM`・`rangeEachEntryM` をクラス名で分けた `enumDropM`・`enumOneM`・
`enumGrepM`・`enumEachEntryM` にした（Range の本体の式は同じ。名前で指す証明はなかった）。

## 意味論の範囲

Hash の `drop`・`one?`（ブロック・パターンも）・`grep`・`grep_v`（ブロックあり・なし）・引数とブロックのない `min`・`max`・ブロックつきの
`each_entry`・`each_key`・`each_value`・`transform_values`・`transform_keys`・`transform_values!`・`transform_keys!`（`hashMoreMethods`。
`builtinEnumTable` の最後）。`one?`・`grep` のパターンが Array か Hash なら `==` で比べる（`hashEqqE`）。
テストプログラム tests/programs/hash_enum_methods.rb（定理の対象）と、Spinel との差の回帰 hash_transform_spinel_bugs.rb、
ランダムな差分テスト harness/hash_enum_check.rb（make check の hash-enum-check）。

## 信頼する基盤

`harness/ast.rb` の `BUILTIN_ENUM_SENDS` に `each_key`・`each_value`・`transform_values`・`transform_keys`・`transform_values!`・
`transform_keys!`（`HASH_BLOCK_METHODS`）を足した。
