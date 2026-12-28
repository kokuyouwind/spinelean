# クラスとモジュールの本体をさらに読む（2026-12-28）

決定の記録は [docs/decisions/2026-12-28-class-body-forms.md](../../decisions/2026-12-28-class-body-forms.md)。

## 補題と定理

`tests/programs/seat_ranks.rb` の全体の出力の定理（`Specs/SeatRanks.lean` の `program_output`）を足した。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。読む側だけで、途中で変わる可視性、入れ子のクラスの名前の表示、モジュールの `append_features` と `initialize`、
何度も通る `Class.new`、本体の定数が作る自分のオブジェクトなどを読む。

## 信頼する基盤

段 `AppendFeaturesPass`・`MixinInitPass`（`harness/source_rewrite_mixin_forms.rb`）と `BodyObjectPass`（`harness/source_rewrite_body_objects.rb`）を
足した。信頼する判定のうち、次が増えた。

- 仮の名前（`M__sr_C`）を元の名前（`M::C`）に戻すところの一覧（`puts`・`print`・式展開・`format`・`%`・`to_s`・`name`）に、もれがないこと
- 別のモジュールの中の同名の定数が、読むところからたどれないこと（そのモジュールを継承・include・値として渡すところが、文面にないとき）
- モジュールの `initialize` を include したクラスに写しても、定数・クラス変数・`super` の行き先が変わらないこと
- 先に作っておいた8個のクラスが、その場で作るクラスと見分けられないこと（`inherited` や `ObjectSpace` などを使うファイルは読まない）
- 本体の定数の式をトップレベルに出しても、定数と `new`・自分の関数が同じものを指すこと
- 途中で変わる可視性を、書いた順に動く文の並びから追えること

確かめているのは `harness/class_form_check.rb`・`harness/visibility_check.rb`・`harness/changed_programs.rb`。
