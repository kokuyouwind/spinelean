# 0.2.0 の前の意味論の誤りの修正

docs/decisions/2026-12-20-semantics-fixes-0-2-0.md

## 主張の変更

変えていない。凍結した主張・既存の補題の主張はそのまま。

## 意味論の範囲

意味論の誤りの修正（2026-12-19 の `make coverage` で、CRuby と Spinel は一致し意味論だけが違ったもの）:

- NoMethodError のメッセージの受け手が nil・true・false なら `for nil` などにした（`Value.noMethodRecv`。二項演算と `-x`）。
  Hash#fetch の KeyError は nil のキーを `nil` と書く（`hashKeyInspect`）
- Integer・Float の `===`、Integer の `**`・`pow`・`fdiv`・`div`、Float の `**` に Rational・Complex を渡したときの値（`numObjArgE?`・
  `numObjEq?`）。`case`/`when` の Integer のリテラルと Rational・Complex の主語も `numObjEq?`（`caseEq`）。Rational を返す累乗と Complex の
  指数は意味論の対象外
- Range#bsearch を range.c の `range_bsearch` の分岐どおりにした（`rangeBsearchE`・`bsearchLongE`・`bsearchBigE`・`bsearchIntE`・
  `bsearchEndlessE`・`bsearchBeginlessE`）。Float の端は `double_as_int64` の整数で探す（`floatAsInt64`・`int64AsFloat`、内部のメソッド
  `nil.%f_to_i64`・`nil.%i64_to_f`）
- Time の `+`・`-` に Float（正確な値がナノ秒の整数倍のときだけ。`timeFloatNs?`）

テストプログラム: `rational_coerce_send.rb`・`range_bsearch_float_endless.rb`・`nil_nomethod_message.rb`・`time_float_add.rb`・
`case_when_rational_spinel_bugs.rb`（Spinel のバグの下書き `reports/2026-12-20-case-when-rational-subject.md`）。

## 信頼する基盤

- `harness/ast.rb`: 複合代入 `x op= e` の `x op e` を、二項演算と同じく `op_call` に読む（Rational・Complex・Set・Time を使うプログラムと、
  Comparable を include するクラスのあるプログラム。`binop_node`）
- `harness/coverage.rb`: Spinel のテストは、出力と期待する出力の行末の `\r` を落としてから比べる（Spinel の Makefile と同じ）
