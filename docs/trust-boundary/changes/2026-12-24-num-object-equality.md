# 数と Rational・Complex を比べる `==`（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-num-object-equality.md](../../decisions/2026-12-24-num-object-equality.md)。

## 補題と定理

`lean/SpinelSem/NumObjectEqLemmas.lean`（公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `evalBinOp_eq_mixed_comm`: 数と Rational・Complex の `==` は、左右を入れ替えても同じ
- `evalBinOp_ne_mixed`: `!=` は `==` の否定。例外と意味論の対象外もそのまま伝わる
- `evalBinOp_eq_int_rat`: Integer と Rational は、分母が 1 で分子が同じときだけ等しい

## 主張の変更

なし。

## 意味論の範囲

- `evalBinOp` の `==`・`!=` が、数と Rational・Complex を値で比べる。前はいつも等しくないとしていた。配列・Hash・Struct の `==`、`count`・`include?`・
  `delete`・`assoc`・`value?`・`key` などもこれで CRuby と一致する
- Rational を作ると文面からわからないプログラム（指数が変数の `2 ** n`）で、その Rational の `+`・`<`・`-@` などは意味論の対象外にした。前は CRuby に
  ない例外を出していた

## 信頼する基盤

`harness/ast.rb` の `num_node?` が、負のリテラルを指数にした `2 ** -1`・`2.pow(-1)` も、Rational を作る形として読む。演算子の読み方が
メソッドの呼び出しに変わるだけで、読める範囲は変わらない。
