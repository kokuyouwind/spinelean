# 小さな書き方の残りを読む（2026-12-29）

決定の記録は [docs/decisions/2026-12-29-short-forms.md](../../decisions/2026-12-29-short-forms.md)。

## 補題と定理

足していない。`FromRuby/RegexpForms.lean`・`FromRuby/RegexpSpecs.lean` は、`line =~ /re/` の読み方が変わったので作り直した。
`Specs/` の証明は書き換えずに通る。

## 主張の変更

変えていない。上の2つのファイルの仕様は、文面は同じで、指すプログラムに「line が nil なら `$~` を変えない」枝が加わった。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

どれも、読む前の文面の書き換えと読み方（`harness/`）。前後が CRuby で同じに動くことを信頼する。

- `source_rewrite_changed_constants.rb`（`ChangedConstantPass`）: 定数の参照がどの代入を指すかを、入れ子・継承・include から文面で決めること
- `source_rewrite_init_returns.rb`（`InitReturnPass`）: `initialize` の値を読まないファイルで、`return` を `break` か lambda の `return` にしても同じこと
- `source_rewrite_interpreter_globals.rb`: `$_` がメソッドの呼び出しごとの変数であること、`$VERBOSE`・`$DEBUG` のはじめの値が false であること
  （`-w`・`-W0`・`-d` を付けずに起動する）、スイッチの付いたファイルを引数なしで起動すること（引数があれば対象外で止まる）
- `source_rewrite_short_forms.rb`: 長い書き方と同じ順で評価すること。`BEGIN` はファイルのどの文よりも先に、文面の順で動く
- `source_rewrite_mixed_objects.rb`: `o.extend(M)` を、o だけのメソッドの定義と `is_a?(M)` の印で表すこと。M が o のクラスにもう混ざっていれば使わない
- `source_rewrite_to_ary.rb`・`source_rewrite_redo.rb`・`source_rewrite_forms.rb`・`source_rewrite_top_names.rb`・`ast_pattern.rb`: 形を増やした
- `ast.rb` の `tilde_call`: `$~` を読むところの `x =~ y` は、x が nil なら `$~` を変えずに nil
- `ast.rb` の `exc_message_read?`: 捕まえた例外の変数と同じ名前の、ブロックの引数は別の変数
- `ast_implicit.rb`・`source_rewrite_defined.rb`・`ast.rb` の `super_uses_block?`・
  `source_rewrite_core_bases.rb`・`source_rewrite_random_draws.rb`: 決定の記録の「直した、前からの違う値」の終わりの5つ

確かめているのは `harness/short_form_check.rb`・`harness/changed_programs.rb`・`harness/rewrite_mix_check.rb`。
