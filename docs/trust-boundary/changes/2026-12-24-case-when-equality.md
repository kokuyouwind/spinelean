# `case` の数のパターンが、オブジェクトの `==` を呼ぶ

決定の記録は [docs/decisions/2026-12-24-case-when-equality.md](../../decisions/2026-12-24-case-when-equality.md)。

## 主張の変更

なし。Lean のファイルは変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。`==` を定義するか Comparable を include するクラスがあるプログラムで、数のパターンを持つ `case/when` を `if` と `==` に、
`case/in` の数のパターンと `2 === v` を `2 == v` に読む。前は、そのクラスのオブジェクトを CRuby・Spinel と違っていつも偽にしていた。

`Expr.caseWhen` は、パターンの比較でメソッドを呼ばない。呼びうる `case` をこの形に読まないことは、下の信頼する基盤が受け持つ。

テストプログラム: `case_user_equality.rb`・`case_comparable.rb`・`case_comparable_spinel_bugs.rb`。

## 信頼する基盤

- `harness/source_rewrite_splat.rb` の `CasePass` が、上の `case` も書き換える。リテラルの `===` を `==` と書いてよいことと、
  範囲・正規表現・クラスの `===` がこのファイルの `==` を呼ばないことに頼る
- `harness/ast.rb` は、Comparable を include するクラスがあるプログラムで数のパターンの `case` が残っていれば断る。`def ==` のあるファイルでは
  `OperatorPass` が断る
- 確かめているのは `harness/splat_check.rb`（書き換えの前後を CRuby で動かして比べる）と、上のテストプログラム
