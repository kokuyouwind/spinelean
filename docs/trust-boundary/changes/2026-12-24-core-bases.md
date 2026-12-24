# `Range`・`Numeric`・`BasicObject` の継承と、`Array`・`Hash`・`String` の継承の広げ方（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-core-bases.md](../../decisions/2026-12-24-core-bases.md)。

## 補題と定理

`lean/SpinelSem/Specs/MoneyNumeric.lean`（`tests/programs/money_numeric.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `cmp_int`・`compare_int`: `Money` の `<=>` と、受けついだ `<`・`>` は、金額と Integer を比べる
- `positive_call`: 受けついだ `positive?` は、金額が正のときだけ true
- `money_new`・`uminus_call`: `Money.new(x)` と `-m` が作るオブジェクト
- `abs_call`: 受けついだ `abs` は、金額が負なら符号を反対にした新しい `Money`、そうでなければ自分そのもの（Spinel モードでは `-x` が 64 ビットに収まるとき）
- `loaded_program`: 上の定理のヒープの前提は、ファイルのクラスの定義を実行した後に成り立つ
- `program_output`: ファイル全体の出力

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変えていない。テストプログラムは `money_numeric.rb`・`core_bases.rb`・`core_subclasses.rb`。

## 信頼する基盤

- 足した書き換え: `CoreBasePass`（`harness/source_rewrite_core_bases.rb`）・`BlankSlatePass`（`harness/source_rewrite_blank_slate.rb`）。
  `CoreBasePass` が親にするクラス `harness/library_sources/core_range.rb`・`core_numeric.rb` も信頼する基盤で、CRuby の `Range`・`Numeric` と同じに動くことを
  `core-base-check` が確かめる
- 広げた書き換え: `CorePass`（`harness/source_rewrite_core.rb`・`source_rewrite_core_subclass.rb`・`source_rewrite_core_traps.rb`）。
  定義し直したメソッドを組み込みの操作が中で呼ぶかは、`harness/implicit_callers.rb` の表に頼る
- 狭めた書き換え: `VisibilityPass` は、private などのメソッドの名前が `defined?` の中にあるファイルを書き換えない
