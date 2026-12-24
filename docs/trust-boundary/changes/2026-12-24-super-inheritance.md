# `super` と、`Array`・`Hash`・`String` を継承するクラスを広げる（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-super-inheritance.md](../../decisions/2026-12-24-super-inheritance.md)。

## 補題と定理

`lean/SpinelSem/Specs/PricedGoods.lean`（`tests/programs/priced_goods.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `goods_price`: `Goods.new.price(n)` は `n * 100`。
- `sale_price`: `class SaleGoods < Goods; include Discounted; include Taxed; end` の `SaleGoods.new.price(n)` は、
  `Taxed#price` → `Discounted#price` → `Goods#price` と `super` でたどった `((n * 100 - 50) * 110).fdiv 100`。
- `sale_price_order`: この値段は、先に税をかけて後で割り引いた値段より、どの n でも 5 安い。include の順で結果が変わることを示す。
- `goods_body`・`discounted_body`: 途中のメソッドの結果。
- `program_output`: ファイル全体の出力。

どれも状態（ローカル変数・オブジェクト・出力）は変えない。前提は、Spinel モードで途中の値が int64 に収まること（`Fits`）。

定理が述べているのは、`super` を直接の呼び出しに書き換えた後のメソッドについて。元の `super` と同じに動くことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、モジュールのメソッドやブロックの中の `super`、ブロックを渡す `super`、`Array`・`Hash`・`String` を継承するクラスの
`initialize`・インスタンス変数・クラスの関数などに広がった。書き換えない条件は決定の記録にある。

## 信頼する基盤

`harness/source_rewrite_super.rb` と `harness/source_rewrite_core_subclass.rb` が、Ruby ソースから意味論の AST への変換に加わった。
ここに誤りがあると、元と違うプログラムについての証明になる。

- 文面から作る ancestors の並びと、`super` の次のメソッド。並びを変える書き方の一覧（`SuperPass::REFLECTION`）に抜けがあると、違うメソッドを呼ぶ
- `Object` などのメソッドを呼ぶ `super` の結果の表（`SuperPass::ROOT`）
- `Array`・`Hash`・`String` の `initialize` と同じに中身を変える式（`CoreSubclass#base_init`）
- 継承したクラスの `each` を、組み込みのメソッドが中で呼ばないことの判定（`CoreSubclass#each_written?`）

`harness/source_rewrite_operators.rb` は、組み込みのクラスに include するモジュールの演算子を書き換えなくなった。
