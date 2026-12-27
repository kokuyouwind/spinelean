# 組み込みのクラスの継承の書き換えの見直し（2026-12-27）

決定の記録は [docs/decisions/2026-12-27-core-inheritance-review.md](../../decisions/2026-12-27-core-inheritance-review.md)。

## 補題と定理

足していない。例外の文面の書き換えが変わったので、`FromRuby/` の3つ（`EarlyExit`・`SeatStatus`・`WithdrawShortage`）を作り直した。`Specs/WithdrawShortage.lean` の
補助の補題 `text_sym`（文面を Symbol にして渡す）は、書き換えに合わせて `text_given`（文面をそのまま渡す）に置き換えた。`withdraw_shortage`・`need_spec` などの仕様は変えていない。

## 主張の変更

主要定理と、メソッドの仕様の主張は変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。CRuby と違う値になっていた形を直し、同じ値になると言えない形は読まないようにした。

## 信頼する基盤

段は足していない。信頼する判定のうち、次が変わった。

- 例外の文面を先に計算するのをやめたので、「作った後で変わらない」という判定は信頼しなくてよくなった。後で変わりうる値は、意味論が対象外で止める
- 自作の `to_s` を組み込みの操作が呼ぶところを、すべて書き出すか止めていること（`ErrorShown#shown_places`・`hidden_shows`）。忘れたところは、違う値になる
- `instance_eval` のブロックの中の名前が、受け手のメソッドを指すこと（`CoreEvalPass#own`）。トップレベルのメソッドや Kernel の private のメソッドと重なる名前は読まない
- `rescue` に書いた式の改行を消しても、同じ式であること（`RescueValuePass#joinable?`）

確かめているのは `harness/core_inheritance_check.rb`・`harness/changed_programs.rb`・`harness/source_rewrite_check.rb`。
