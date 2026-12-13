# Struct の添字・each_pair・eql? と Enumerable

docs/decisions/2026-12-13-struct-enumerable.md

## 主張の変更

変えていない。

## 意味論の範囲

`Struct.new` が作るメソッド（`structMethods`）に、`size`・`length`・`values`・`deconstruct`・`[]`・`[]=`・`each_pair`・`eql?`
（`structIndexMethods`）と、`include Enumerable` したクラスに写すのと同じ Enumerable のメソッドを足した。
`include Enumerable` したクラスと Struct に、`compact`・`drop`・`each_entry`・`one?`（`enumExtraMethods`）を足した。
添字の Float・nil など、`dig`、ブロックなしの `each_pair` は意味論の対象外。テストプログラム `tests/programs/struct_enum.rb`。

## 信頼する基盤

`harness/ast.rb` の「組み込みの名前のクラス・定数」の判定（`class C` の再オープン、`C = Struct.new`、定数への代入）を、
読み込んだプロセスの `Object.const_defined?` から、何も読み込まない CRuby のトップレベルの定数の表 `CoreMethods::CONSTANTS`
（harness/tables_check.rb --update の生成物。make check の tables-check が CRuby と一致するかを確かめる）に変えた。
bin/spinelean から読むときの判定は変わらない。harness/feature_coverage.rb のように、ハーネスのプロセスが試し書きを評価して
定数を作っても、判定が変わらなくなった。
