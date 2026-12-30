# クラス・モジュールの本体、可視性、自作の new の書き換えをやめる条件を狭める（2026-12-30）

決定の記録は [docs/decisions/2026-12-30-class-body-stops.md](../../decisions/2026-12-30-class-body-stops.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

どれも、読む前の文面の書き換え（`harness/`）。前後が CRuby で同じに動くことを信頼する。足した段は `source_rewrite_name_texts.rb`
（`public_send("a" + "b")` の名前をつなぐ）の1つ。判定のうち、次が増えた。

- `source_rewrite_visibility.rb`: `case` や `grep` は private の `===` も呼ぶこと。`alias f initialize` の f は private で、`super`・`__method__`・中の def がなければ、同じ本体の def と同じに動くこと
- `source_rewrite_own_new.rb`・`source_rewrite_error_makers.rb`: 開いていない組み込みの例外クラスの `new`・`allocate` は組み込みのもので、例外の写しは自作の `allocate` を呼ばないこと。`Struct.new` が作ったクラスは自分の `new` を持つこと
- `source_rewrite_dynamic_defs.rb`: まだ動いていない `def self.new` より前の `new` は、ふつうのクラスだけを継承するクラスなら組み込みの `new` であること
- `source_rewrite_eval_bodies.rb`・`source_rewrite_hook_bodies.rb`: lambda・def・`define_method` のブロックの中の `return` は、そこだけを抜けること
- `source_rewrite_method_table.rb`: 変換のメソッドを `remove_method` した後は、上のクラスの同じメソッドを呼ぶこと。その後に何も呼ばない `undef` は、結果に出ないこと
- `source_rewrite_modules.rb`: `extend self` のモジュールのメソッドは、include したクラスでも public であること
- `source_rewrite_module_values.rb`: ないメソッドの例外の文で、クラスとモジュールの名前の違いは `for class`・`for module` の後だけに出ること
- `source_rewrite_value_constants.rb`: `require` のないファイルで、組み込みのクラスにもこのファイルにもない定数は、どのクラスから読んでも NameError になること
- `source_rewrite_plain_forms.rb`: クラスの本体の、rescue も ensure もない `begin … end` は、中の文を並べたものと同じこと
- `source_rewrite_struct_bases.rb`: Struct のメンバーは `instance_variables` に出ず、`initialize` を定義していない Struct の `allocate` は、メンバーが全部 nil の値と同じこと
- `source_rewrite_main_self.rb`・`source_rewrite_hidden_class.rb`: main の値は、`self` を読む最初の文より前に作れば、いつ作っても同じこと。例外を受け取る変数は、rescue が入れたものだけであること

main に前からあった違う値を3つ直した（`x = self` の値、`alias f initialize` の可視性、Struct のクラスの `def self.new` の中の `super`）。

確かめているのは `harness/class_stop_check.rb`・`harness/changed_programs.rb`・`harness/source_rewrite_check.rb`・`harness/rewrite_mix_check.rb`。
