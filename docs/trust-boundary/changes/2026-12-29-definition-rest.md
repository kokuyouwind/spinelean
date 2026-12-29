# クラスの本体とメソッドの定義の残りの形を読む（2026-12-29）

決定の記録は [docs/decisions/2026-12-29-definition-rest.md](../../decisions/2026-12-29-definition-rest.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

どれも、読む前の文面の書き換えと読み方（`harness/`）。前後が CRuby で同じに動くことを信頼する。

- `source_rewrite_record_aliases.rb`（`RecordAliasPass`）: 書き下したクラスが、残した使い方について Struct・Data のクラスと同じに答えること。
  同じと言えないメソッドの名前は、CRuby の Struct・Data から作った表で断る
- `source_rewrite_main_methods.rb`（`MainMethodPass`）: 呼び出しの self が main かどうかを文面で決めること
- `source_rewrite_forms.rb`（`SingletonPass`）: `dup`・`clone` の写しは、インスタンス変数も `initialize` もないクラスの、新しい値と同じ
- `source_rewrite_visibility.rb`（`VisibilityPass`）: CRuby が `to_str`・`to_ary`・`to_hash`・`to_int`・`to_a`・`to_sym`・`to_proc`・`to_path` を中で
  呼ぶときに可視性を見ないこと。例外は組み込みの値の `==` で、`==` か `<=>` を定義したファイルでは使わない
- `source_rewrite_super.rb`・`source_rewrite_modules.rb`・`source_rewrite_class_names.rb`・`source_rewrite_method_table.rb`・
  `source_rewrite_errno.rb`・`source_rewrite_constant_lookups.rb`・`source_rewrite_same_forms.rb`: 形を増やした
- `ast.rb`・`ast_class_body.rb`: 空の `class << self; end` は何もしない。後に書いたトップレベルの def を `f` と呼ぶところは読まず、
  `EarlyNamePass` が NameError にする
- 同じく、後に書いた def をブロック付きで呼ぶところは NoMethodError にする（`rescue` のあるファイルだけ。ないファイルでは例外の文を比べない）
- `source_rewrite_methods.rb`: `to_proc` した値に `parameters` を聞くことがあるファイルでは、引数の名前が違う代わりの lambda を作らない
- `ast.rb` の `case_option_call`: `upcase` などを自作したクラスがあっても、String の `:turkic` は `%case_opt` に通す

確かめているのは `harness/definition_rest_check.rb`・`harness/changed_programs.rb`・`harness/rewrite_mix_check.rb`。
