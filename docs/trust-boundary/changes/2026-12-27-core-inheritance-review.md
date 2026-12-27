# 組み込みのクラスの継承の書き換えの見直し（2026-12-27）

決定の記録は [docs/decisions/2026-12-27-core-inheritance-review.md](../../decisions/2026-12-27-core-inheritance-review.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。CRuby と違う値になっていた形を直し、同じ値になると言えない形は読まないようにした。

## 信頼する基盤

段は足していない。信頼する判定のうち、次が変わった。

- 例外の文面が、作った後で変わらないこと（`ErrorTexts#text_changes?`）。渡した変数を追うのをやめ、中身を書き換える操作の相手が、全部ほかから見えない入れ物かを調べる
- `instance_eval` のブロックの中の名前が、受け手のメソッドを指すこと（`CoreEvalPass#own`）。トップレベルのメソッドや Kernel の private のメソッドと重なる名前は読まない
- `rescue` に書いた式の改行を消しても、同じ式であること（`RescueValuePass#joinable?`）

確かめているのは `harness/core_inheritance_check.rb`・`harness/changed_programs.rb`・`harness/source_rewrite_check.rb`。
