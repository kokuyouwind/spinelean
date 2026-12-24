# `$~` を書くメソッドと `$1` を一緒に使う形を読む（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-last-match.md](../../decisions/2026-12-24-last-match.md)。

## 補題と定理

`lean/SpinelSem/Specs/LastMatchWriters.lean`（`tests/programs/last_match_writers.rb`）の `program_output`: ファイル全体の出力。
公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。`$~` を読むメソッドの中で、正規表現を渡す `[]`・`slice`・`partition`・`start_with?`・`===`・`case`/`when` などを読めるようになった。

これまで読んでいた `s[re]` のうち、後の `$1` が誤った値になるものは、書き換えるか、読まないようにした。

## 信頼する基盤

- `harness/source_rewrite_last_match.rb`: `match` を先に呼んで決めた `$~` が、もとのメソッドの書く `$~` と同じこと
- `harness/regexp_values.rb`: 正規表現になりえない式だと文面から決めること
- `harness/ast.rb`: `$~` を書く呼び出しを、メソッドの名前と引数から全部見つけること

確かめているのは `harness/last_match_check.rb`（`make check` の `last-match-check`）と `harness/source_rewrite_check.rb`。
