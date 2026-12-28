# 読めない呼び出しが1つあっても、そこへ来るまでは動かす（2026-12-28）

決定の記録は [docs/decisions/2026-12-28-late-calls.md](../../decisions/2026-12-28-late-calls.md)。

## 補題と定理

`tests/programs/alarm_level.rb` の全体の出力の定理（`Specs/AlarmLevel.lean` の `program_output`）と、`n ≤ 9` のときの仕様
`level_call` を足した。

## 主張の変更

変えていない。書き換えの中の `x == true` を `true == x` にしたので、`BankersRound`・`DraftVersion`・`ParcelLabels`・`RegexpForms`・
`ShelfSlots` の生成物が変わった。どの証明も書き換えずに通る。

## 意味論の範囲

`Eval.lean` は変更なし。読めない呼び出しのあるファイルも、そこへ来るまでは動かす。来たら対象外で止まる。

## 信頼する基盤

- `harness/ast.rb` の `late_read`: ほかの読み方がなくなった後だけに使うこと。読めない呼び出しに来たら、必ずそこで止まること。
  呼び出しが前の動きを変えるもの（`NOT_LATE` の `exec`・`exit!`・`fork`）のほかにないこと
- 知らないメソッドを受け手つきで呼んだとき、意味論が NoMethodError にするのは、受け手のクラスが本当に持たない名前だけであること
  （`CoreMethodData.lean` の表。`tables-check` が CRuby と比べている）
- `harness/source_rewrite_self_calls.rb`（`SelfCallPass`）: `__method__`・`fail`・`pp`・省いた self・組み込みのクラスの別名・2度書いた引数の
  書き換え
- `pp` は、出力先が端末でなく、環境変数 `COLUMNS` もないとき（幅 80 桁）の形にする。**定理に出てこない前提**

確かめているのは `harness/late_call_check.rb`・`harness/changed_programs.rb`。
