# String の split・sub・列挙の残りと、計算で作った文字列の書き換え（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-string-forms.md](../../decisions/2026-12-25-string-forms.md)。

## 補題と定理

`lean/SpinelSem/Specs/StringForms.lean`（`tests/programs/string_forms.rb`）の `program_output`: ファイル全体の出力。
公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。`last_match_writers.rb`・`output_port.rb`・`regexp_forms.rb` は、読んだ後の AST が変わったので、
全体の出力の定理が指すプログラムも変わる。出力は同じ。

## 意味論の範囲

`Eval.lean` は変更なし。個数つきの `split`、`each_byte` などの列挙、空の行で区切る `lines`、文字列のパターンの `sub!`・`gsub!` のブロックと、
`join`・`map`・`a + b`・`s[0, 2]` で作った文字列を後で書き換える形を読めるようになった。

## 信頼する基盤

- `harness/source_rewrite_strings.rb`: 表に書いた形が、もとの書き方と同じ値を返すこと
- `harness/source_rewrite_last_match.rb`: `$~` を後で読まないと決めるとき、`gsub` などのブロックの中の読み取りを数えないこと
- `harness/fresh_strings.rb`: `join`・`%`・String の `+` と `[]` が、いつも新しい String を返すこと

確かめているのは `harness/string_form_check.rb`（`make check` の `string-form-check`）、`harness/last_match_check.rb`、`harness/source_rewrite_check.rb`。
