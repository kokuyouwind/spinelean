# 組み込みのクラスの Enumerable の残り

docs/decisions/2026-12-14-builtin-enum-rest.md

## 主張の変更

変えていない。

## 意味論の範囲

Enumerator に `compact`・`drop`・`grep`・`grep_v`・ブロックつきの `each_entry`・`one?`（パターンの引数を含む）を足した（`enumrMoreMethods`）。
Enumerable の本体のブロックつきの `sort`（`enumSortBlkE`）を足し、Enumerator・Range・Hash・Struct・`include Enumerable` したクラスで使えるようにした。
テストプログラム `tests/programs/enumr_rest.rb`。
