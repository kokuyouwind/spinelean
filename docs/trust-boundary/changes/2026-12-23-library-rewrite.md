# require するライブラリと、演算子・to_s を定義するクラスの書き換え（2026-12-23）

決定の記録は [docs/decisions/2026-12-23-library-rewrite.md](../../decisions/2026-12-23-library-rewrite.md)。

## 補題と定理

`lean/SpinelSem/Specs/MoneyOperator.lean`（`tests/programs/money_operator.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `money_plus`: `Money.new(x) + Money.new(y)` は `Money.new(x + y)` と同じ値（Spinel モードでは和が 64 ビットに収まることが前提）。
- `total_money`・`total_int`: 本体が `a + b` だけの同じ `total` が、Money には Money の足し算、Integer には Integer の足し算をする。
- `program_output`: ファイル全体の出力。

定理が述べているのは、書き換えた後の `__sr_plus(a, b)` について。`a + b` がこの呼び出しになることは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、決定の記録にある `require` と、演算子・`to_s` の定義のぶんだけ広がった。

## 信頼する基盤

どれも、Ruby ソースから意味論の AST への変換の一部で、ここに誤りがあると、元と違うプログラムについての証明になる。

- `harness/source_rewrite_operators.rb`: 演算子と `to_s` の書き換え。
- `harness/source_rewrite_libraries.rb`: `require` の書き換え。
- `harness/library_sources/`: strscan・ostruct・json・monitor を spinelean の Ruby で書いたもの。CRuby の実物と同じに動くことは、これらを使うテストの前後を比べて確かめただけで、証明はない。
- `harness/ast.rb`: 呼び出し `__sr_out_of_model("…")` を、どのクラスも持たないメソッドの呼び出しとして読み、意味論の対象外で止める。

`harness/source_rewrite_check.rb` が、文面が変わる 2,687 本の前後を CRuby で動かして比べた（比べられない 18 本を除いて全部同じ）。
