# at_exit と END を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-exit-hooks.md](../../decisions/2026-12-25-exit-hooks.md)。

## 補題と定理

`lean/SpinelSem/Specs/ExitHooks.lean`（`tests/programs/exit_hooks.rb`）の `program_output`: ファイル全体の出力。
公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。`at_exit` と `END` を、ブロックをためて最後に呼ぶ形に書き換えて読めるようになった。

## 信頼する基盤

- `harness/source_rewrite_exit_hooks.rb`: ためたブロックを、CRuby がプログラムの終わりに動かすのと同じ順に、同じ `$!` で呼ぶこと。`ensure` を通らずに終わる形（`exit!` など）を全部見つけて断ること

確かめているのは `harness/fixed_code_check.rb`（`make check` の `fixed-code-check`）と `harness/source_rewrite_check.rb`。
