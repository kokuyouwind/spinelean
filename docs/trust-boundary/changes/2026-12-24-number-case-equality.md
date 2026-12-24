# 数の `===` が、相手の `==` を呼ぶ

決定の記録は [docs/decisions/2026-12-24-number-case-equality.md](../../decisions/2026-12-24-number-case-equality.md)。

## 補題と定理

`lean/SpinelSem/NumCaseEqLemmas.lean`: `n === w` の結果は `n == w` の結果（`int_eqq_run`）。数どうしなら `n = m`（`int_eqq_int`）、
相手がユーザーのクラスのオブジェクトなら、その `==` に n を渡した結果を true か false にしたもの（`int_eqq_ref`）。

## 主張の変更

なし。

## 意味論の範囲

- Integer・Float の `===` は、相手がユーザーのクラスのオブジェクトなら、その `==` を呼ぶ。前はいつも偽で、CRuby と違っていた。
  `any?(2)`・`grep(2)`・`in ^n`・`when n` も同じ
- 数の `==`・`!=`・`===` は、相手の `==` が返した値を true か false に直す（`boolO`）。前はそのまま返していて、CRuby と違っていた
- 無限大・NaN と Complex の `==`・`!=`・`===` に答える（前の `==` は対象外）
- String の `===`・`eql?` は、相手がユーザーのクラスのオブジェクトなら偽（前は対象外）

テストプログラム: `number_case_equality.rb`・`number_case_equality_spinel_bugs.rb`・`pattern_predicate_spinel_bugs.rb`・
`case_float_pattern_spinel_bugs.rb`・`number_equality_bool.rb`・`case_subject_once.rb`。ランダムな差分テストは `harness/value_key_check.rb`。

## 信頼する基盤

`harness/ast.rb`・`ast_pattern.rb` は、数の `===` を `==` に読み替えない。`CasePass` は、書き換えた `if` の中でも `===` を書き、
比べる値を書き換えるかもしれないパターンがあれば、値を先に1度だけ読む（前は `when n` などで読み直していた）。
どちらも、読む側が頼る仮定が減った。
