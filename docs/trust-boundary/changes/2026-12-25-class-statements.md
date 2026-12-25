# クラス変数と、式やループの中の class・def を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-class-statements.md](../../decisions/2026-12-25-class-statements.md)。

## 補題と定理

`lean/SpinelSem/Specs/SharedSales.lean`（`tests/programs/shared_sales.rb`）。公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

- `program_output`: ファイル全体の出力
- `sell_call`・`sell_pair_call`: 売り上げに足す。`Stand` の `sell_pair` も、`Shop` と同じ変数に足す。Spinel モードでは和が int64 に収まることが前提
- `close_call`・`report_call`: 締めたときの売り上げを写す。締める前の `report` は -1
- `report_total`: `Shop.sell(x)`、`Stand.sell_pair(y)`、`Shop.close` の後の `Shop.report` は、2つのクラスの売り上げの合計

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。クラス変数、式やループの中の class・def、`const_missing`、`binding` などを、書き換えて読めるようになった。

これまで読んでいて値が違っていた形が1つあった。lambda のあるファイルの、トップレベルの proc の中の `return` は、読まないことにした。

## 信頼する基盤

- `harness/source_rewrite_class_variables.rb`: どのクラスが同じクラス変数を分け合うかと、値が入る前に読まれうるかを、文面から正しく決めること。決められない形を残すこと
- `harness/source_rewrite_class_statements.rb`: class の本体の文を外に出しても、動く順と `self`・局所変数の見え方が変わらないこと。`TypeError` になる class・module の文を正しく見つけること
- `harness/source_rewrite_const_missing.rb`・`harness/source_rewrite_bindings.rb`・`harness/source_rewrite_literal_forms.rb`: 書き換えの前後が同じに動くこと
- `harness/ast.rb`: トップレベルの proc の中の `return` を、lambda のあるファイルで断ること

確かめているのは `harness/class_statement_check.rb`（`make check` の `class-statement-check`）と `harness/source_rewrite_check.rb`。
