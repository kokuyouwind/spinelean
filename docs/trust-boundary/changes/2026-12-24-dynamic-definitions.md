# 条件や式の中の class・def、組み込みと同じ名前の def、`alias $a $b` を読む（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-dynamic-definitions.md](../../decisions/2026-12-24-dynamic-definitions.md)。

## 補題と定理

`lean/SpinelSem/Specs/SalePrice.lean`（`tests/programs/sale_price.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `price_call`: 効いている def の番号が `i` のとき、`price(n)` は `i = 1` なら `n * 100`、そうでなければ `n * 50` を返し、状態を変えない。
- `start_sale_open`: `start_sale(true)` は `:price` を返し、番号を 2 にする。ほかは変えない。
- `start_sale_closed`: `start_sale(false)` は nil を返し、何も変えない。
- `half_price`: 最初の値段は、`start_sale(true)` の後の値段の2倍。
- `program_output`: ファイル全体の出力。

`price_call` と `half_price` は、値段が（Spinel モードでは）int64 に収まることを前提にする。
定理が述べているのは、書き換えた後の、番号で本体を選ぶ `price` について。Ruby の def の文が定義を差し替える動きと同じことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、条件・繰り返し・式・メソッドの中の def と class、途中の `def C.f`・`def o.f`、組み込みと同じ名前の
トップレベルの def、継承したメソッドの `alias`、`alias $new $old`、クラスの本体の `rescue`・`ensure` に広がった。

## 信頼する基盤

`harness/source_rewrite_dynamic_defs.rb`・`harness/source_rewrite_top_names.rb`・`harness/source_rewrite_global_alias.rb` と、
`harness/source_rewrite_bodies.rb`・`harness/source_rewrite_forms.rb` に足した部分、`harness/ast.rb`・`harness/ast_class_body.rb` の
クラスの本体で値を捨てるリテラルと `case` の読み方が、Ruby ソースから意味論の AST への変換に加わる。
ここに誤りがあると、元と違うプログラムについての証明になる。

- 番号で本体を選ぶ def と、最後に動いた def の文が効くという Ruby の決まりが同じこと
- まだ動いていない def を呼んだときの例外のクラスと文面、`super` に進む条件
- 定義があるかどうかで組み込みの動きが変わる名前（`ASKED`）と、定義の一覧や場所を見せる名前（`HIDDEN`）に抜けがないこと
- 組み込みと同じ名前の def に、組み込みやレシーバのある呼び出しが届かないという判定
