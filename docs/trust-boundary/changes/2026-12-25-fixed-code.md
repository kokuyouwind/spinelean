# 文面だけから結果が決まる書き方を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-fixed-code.md](../../decisions/2026-12-25-fixed-code.md)。

## 補題と定理

`lean/SpinelSem/Specs/FixedCode.lean`（`tests/programs/fixed_code.rb`）の `program_output`: ファイル全体の出力。
公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。`defined?`、文面の決まった `eval`、`Proc.new(&b)` などを、書き換えて読めるようになった。

これまで読んでいて値が違っていた形が3つあった。private のメソッドを、レシーバとブロックを付けて呼ぶ形と、
クラスでない定数の下に `A::C = 1` と書く形は、読まないことにした。`class C` の後の `module C` は `TypeError` になる。

## 信頼する基盤

- `harness/source_rewrite_defined.rb`: 文面から、定数・メソッド・変数がその場所で定義されているかを正しく決めること。決められない形を残すこと
- `harness/source_rewrite_fixed_code.rb`: `eval` の中の文面を、その場に書いても同じに動くこと
- `harness/source_rewrite_same_forms.rb`: 書き換えの前後が同じに動くこと
- `harness/source_rewrite_dynamic_defs.rb`: 種類の違う `class C`・`module C` を見つけ、例外の message が見えるファイルを断ること

確かめているのは `harness/fixed_code_check.rb`（`make check` の `fixed-code-check`）と `harness/source_rewrite_check.rb`。
