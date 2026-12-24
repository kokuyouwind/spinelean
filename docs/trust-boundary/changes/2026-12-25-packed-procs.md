# 呼び出し元がわからない proc と、`class_eval`・フックの本体を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-packed-procs.md](../../decisions/2026-12-25-packed-procs.md)。

## 補題と定理

`lean/SpinelSem/Specs/HookDiscount.lean`（`tests/programs/hook_discount.rb`）:

- `program_output`: 全体の出力（CRuby モードと Spinel モードで同じ）
- `discounted_call`・`discounted_price_call`: `included` の本体が足した `discounted` は、値段から 30 を引いた数を返す。30 以下なら 0
- `pack_price_call`: 文字列の `class_eval` が作った `times3` は、値段の 3 倍を返す
- `discounted_range`: 割引の後の値段は 0 以上で、0 以上の値段なら元の値段を超えない

依存する公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、どこから呼ばれるかが決まらない Proc の必須でない引数・`*r`・`&b`、`Method` の値に渡すキーワード引数、
`class_eval` のブロックと文面に書いた文字列、フックの長い本体、`extend Enumerable` したクラスに広がった。

## 信頼する基盤

`harness/source_rewrite_packed_procs.rb`・`source_rewrite_method_keywords.rb`・`source_rewrite_eval_bodies.rb`・`source_rewrite_hook_bodies.rb`・
`source_rewrite_class_enumerable.rb` と、`source_rewrite_define_method.rb`・`source_rewrite_dynamic_defs.rb`・`source_rewrite_procs.rb` に足した部分が、
Ruby ソースから意味論の AST への変換に加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- Proc を文面に見えないところで呼ぶもの（`HIDDEN` の一覧）に抜けがないこと。抜けると、配列で受け取る Proc に値がそのまま渡る
- proc と lambda の、引数の数と配列の分け方の違いが、`call` のところで再現されること
- `class_eval` の本体とクラスの本体で違うもの（定数の探し方、ローカル変数、可視性、`self`）を、書き換えるか断るかしていること
- フックが動くところの一覧に抜けがなく、動く順が変わらないこと

検査は `make eval-body-check`（`harness/eval_body_check.rb`）で、書き換えの前後と意味論をランダムなプログラムで比べる。
