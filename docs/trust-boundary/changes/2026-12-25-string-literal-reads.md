# 同一性か凍結が見えうるリテラルの読み方（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-string-literal-reads.md](../../decisions/2026-12-25-string-literal-reads.md)。

## 補題と定理

`lean/SpinelSem/Specs/TaggedName.lean`（`tests/programs/tagged_name.rb`）:

- `program_output`: ファイル全体の出力（どちらのモードでも同じ）
- `tagged_nil`: `tagged(nil)` は、どちらのモードでも、新しい `"guest!"` を返す

公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。`draft_version.rb`・`enumerable_defs.rb`・`mutable_str_array.rb`・`regexp_forms.rb`・`string_forms.rb`・`thread_relay.rb` は、
トップレベルの文の読み方が変わったので、全体の出力の定理が指すプログラムも変わる。出力とメソッドの仕様は同じ。

## 意味論の範囲

`Eval.lean` は変更なし。リテラルを `<<` などで書き換える形と、リテラルの `frozen?`・`equal?` を読めるようになった。

## 信頼する基盤

- `harness/ast.rb` の `literals_as`: リテラルを包まないファイル（`+x`、凍結を調べないファイルの `.freeze`）を見分けること
- `harness/fresh_strings.rb`: リテラルを `%str_lit` に、`equal?` を `%same_frozen` に読むこと

確かめているのは `harness/string_identity_check.rb`。
