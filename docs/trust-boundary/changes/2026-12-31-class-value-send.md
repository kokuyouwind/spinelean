# クラスの値への send と、initialize の呼び直し

docs/decisions/2026-12-31-class-value-send.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs/RestartedSteps.program_output` | tests/programs/restarted_steps.rb の全体の出力（bin/spinelean が作る） |
| `Specs/RestartedSteps.send_initialize`・`restart_sets` | どんな値 `v` でも、できあがったオブジェクトの `initialize(v)` の呼び直しは、同じ番地の `@n` だけを `v` にして `v` を返す |
| `Specs/RestartedSteps.n_after_restart` | 呼び直した後の `n` は、前の値によらず、渡した値 |
| `justCut_ascii`（StrQueryLemmas.lean） | 詰め物が ASCII だけなら、`ljust`・`rjust` は `justCut` の形にならない |

## 主張の変更

凍結した主張は変えていない。補題を2つ弱めた（ユーザーが承認）。

- `evalSend_str_ljust_utf8`・`evalSend_str_rjust_utf8`（StrQueryLemmas.lean）に、前提 `justCut 0 s.toList w p.toList = false`（`rjust` は 1）を
  足した。`"abc".ljust(4, "hé")` は CRuby と違う値（`ascii_only?` と Hash のキー）になっていたので、対象外にした。前提がないと成り立たない
- ASCII の版 `evalSend_str_ljust`・`evalSend_str_rjust` の主張は変えていない

## 意味論の範囲

- クラスの値の、継承したクラスの関数、`include?`・`is_a?`・`superclass`・`new`・`exception`・`itself`、大小の比較、これらの `send`
- できあがったオブジェクトの `initialize` の呼び直し（`self` の呼び出しと `send`）
- 自作クラスのオブジェクトへの `send` で呼ぶ、`==`・`eql?`・`===`・`<=>`・`is_a?`・`instance_of?`・`dup`・`clone`・`to_s`・`inspect`・`display` と、
  トップレベルの `def`
- `initialize_dup`・`initialize_clone`・`initialize_copy` を持つクラスの `dup`・`clone`
- 整数・nil・シンボルなどを `self` にした `@x`（いつも nil）、`Struct` のメンバー `p`
- 新しく対象外にした形: ASCII の文字列の `ljust`・`rjust`・`center` で、ASCII でない詰め物の ASCII の部分だけを使うもの

## 信頼する基盤

- `harness/ast.rb`: `initialize` の呼び直しを `__send__(:initialize, …)` に、受け手つきのものを `public_send(:initialize, …)` に読む。
  片方がクラスの定数の `<`・`<=`・`>`・`>=` を、左辺がクラスかで分ける
- `harness/ast_class_body.rb`: 名前だけで呼ばれうるクラスの関数も、下のクラスに写す
- `harness/source_rewrite_module_values.rb`: クラスに変えたモジュールに、印の関数 `__sr_module` をつける
- `harness/source_rewrite_send.rb`・`harness/ast_block_pass.rb`: `Symbol#to_proc` などの public の呼び出しは、private の名前がありうるファイルでは
  `__send__(:public_send, …)` に書く
- 前からある誤りの直し: `source_rewrite_handed_blocks.rb`（代入した定数の `new` のブロック）、`source_rewrite_range_walk.rb`（`each_cons` の大きさ）、
  `source_rewrite_enum_for.rb`（後に書いたクラスの定数）
- 検査: `class-value-check`（`harness/class_value_check.rb`）
