# String の `equal?`・`frozen?` を読める所を広げる（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-string-identity.md](../../decisions/2026-12-25-string-identity.md)。

## 補題と定理

`lean/SpinelSem/Specs/DefaultName.lean`（`tests/programs/default_name.rb`）:

- `program_output`: ファイル全体の出力
- `guest_name_nil`: `guest_name?(nil)` はいつも true。凍結した `"guest"` を1つ作るほかに、状態を変えない
- `guest_name_given`: 凍結していない String を渡すと、いつも false で、状態を変えない

公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。既にある生成物も変わらない。

## 意味論の範囲

`Eval.lean` は変更なし。`equal?`・`frozen?` で調べる計算した文字列、`if`・`||`・`&&` の枝にある計算した文字列、
`# frozen_string_literal: true` のファイルのリテラルの凍結を読めるようになった。

## 信頼する基盤

- `harness/fresh_strings.rb`: 枝の値を包む場所と、`equal?`・`frozen?` の両側を包むこと
- `harness/ast.rb` の `frozen_literals?`: Prism の印から、`# frozen_string_literal: true` が効いているファイルを見分けること

包む式を探す `harness/string_flow.rb` は、信頼する基盤に入らない。見落としても、意味論が対象外で止まるだけのため。

確かめているのは `harness/string_identity_check.rb`（`make check` の `string-identity-check`）と `harness/freeze_check.rb`。
