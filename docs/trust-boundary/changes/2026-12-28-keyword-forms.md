# キーワードを渡す形の残りを読む（2026-12-28）

決定の記録は [docs/decisions/2026-12-28-keyword-forms.md](../../decisions/2026-12-28-keyword-forms.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。読む側だけで、`curry` に渡すキーワード、引数の数が合わない組み込みの `new`・`Math` の関数、呼び出しより後で定義するクラスに
渡すキーワード、`keyword_init: true` の Struct の見せ方と文字列のキーなどを読む。

## 信頼する基盤

段は足していない。信頼する判定のうち、次が増えた。

- まだ定義されていないかもしれないクラスを、値のクラスの名前（`v.class.to_s`）で見分けられること（自分の `class`・`self.to_s`・`Class.new` があるファイルは読まない）
- `Hash.new`・`Array.new`・`String.new`・`Set.new`・`StringIO.new` と `Math` の関数の、引数の数の範囲と ArgumentError の文が CRuby と同じこと
- `curry` が、キーワードを最後の値の Hash にし、必須のキーワードを必須の引数1つに数えること
- `keyword_init: true` のクラスの値を見せるところの一覧に、もれがないこと（もれうる書き方のファイルは読まない）
- `**x` の式を動かす前に、前の引数の変数を読んでおけば、評価の順が変わらないこと

確かめているのは `harness/keyword_form_check.rb`・`harness/keyword_box_check.rb`・`harness/struct_base_check.rb`・`harness/changed_programs.rb`。
