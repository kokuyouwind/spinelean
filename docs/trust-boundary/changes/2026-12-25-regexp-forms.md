# 正規表現まわりの書き方を、書き換えて読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-regexp-forms.md](../../decisions/2026-12-25-regexp-forms.md)。

## 補題と定理

`lean/SpinelSem/Specs/RegexpForms.lean`（`tests/programs/regexp_forms.rb`）の `program_output`: ファイル全体の出力。
公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。`$+`・`$~ = v`・`Regexp.last_match(式)`・`/#{x}/o`・`x.is_a?(Regexp)`・`RegexpError` と、
`$~` を読むメソッドの中の `slice!(re, 組)`・位置つきの `byteindex`・`s[re] = v` を読めるようになった。

## 信頼する基盤

- `harness/source_rewrite_regexp.rb`: 表に書いた形が、もとの書き方と同じ値を返すこと
- `harness/source_rewrite_last_match.rb`: `s[re] = v` などを、`match` を先に呼んで決めた `$~` で読むこと。バイトの位置を文字の数に直すこと
- `harness/source_rewrite_values.rb`: `Regexp.union` が返す正規表現の中身と、TypeError になる値
- `harness/ast.rb`: `$~ = v` を、メソッドの呼び出しごとの `$~` への代入に読むこと

確かめているのは `harness/last_match_check.rb`（`make check` の `last-match-check`）と `harness/source_rewrite_check.rb`。
