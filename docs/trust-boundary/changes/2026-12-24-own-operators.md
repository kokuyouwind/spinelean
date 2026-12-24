# クラス自身の代入のメソッドと、`!`・`!=`・`=~`、クラスの値の演算子を読む（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-own-operators.md](../../decisions/2026-12-24-own-operators.md)。

## 補題と定理

`lean/SpinelSem/Specs/RateLimit.lean`（`tests/programs/rate_limit.rb`）:

- `program_output`: 全体の出力（CRuby モードと Spinel モードで同じ）
- `change_rate_call`: `Rate.percent = n` を最後の式にしたメソッドは、代入のメソッドが返す値ではなく n を返し、割引率は n と 50 の小さいほうになる
- `percent_call`: `Rate.percent` は、いまの割引率を返す
- `sold_out_stock`・`sold_out_nil`: `!stock` は、クラスが定義した `!` を呼ぶ（残りが 0 のときだけ true）。nil では、ふつうの `!` になる

依存する公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、クラス自身の代入のメソッド、`!`・`!=`・`=~` の定義、変数に入れたクラスの演算子、
演算子を定義したファイルの `sum`・`inject(:+)`・並べ替え・`index(v)`・`count(v)` に広がった。

## 信頼する基盤

`harness/source_rewrite_class_writer.rb` と、`harness/source_rewrite_operators.rb`・`harness/source_rewrite_modules.rb` に足した部分が、
Ruby ソースから意味論の AST への変換に加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- 代入の式の値が右辺の値になり、受け手と右辺の評価の順が変わらないこと
- `x=` や演算子を持つクラスの一覧（継承と extend を含む）に抜けがないこと
- `sum` の関数が、Array#sum と同じところで組み込みの足し算から `+` に切り替わること
- `o.x += v` のような代入で、右辺が受け手の変数を替えても、読んだ相手に書くこと
- クラス自身だけが `==`・`=~` を定義したときも、相手がそのクラスなら呼び分けること（`1 == C`、`"a" =~ C`、`[C] == [D]`）
- `sort` などの答えが数か nil と決まる形（`sign?`）に、自作のオブジェクトを返すものが入らないこと

検査は `make own-operator-check`（`harness/own_operator_check.rb`）で、書き換えの前後と意味論をランダムなプログラムで比べる。
