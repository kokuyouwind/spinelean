# 数と Rational・Complex を比べる `==`（2026-12-24）

数だけを見る二項演算の `==`（`evalBinOp`）が、Rational・Complex を数でない値と同じに扱い、いつも偽を返していた。[2026-12-24-out-of-model.md](2026-12-24-out-of-model.md)
で `2 ** -1` が Rational を返すようにしたので、Rational と書いていないプログラムでも CRuby と違う値になった。

```ruby
[2 ** -1].count(0.5)          # CRuby は 1。直す前の意味論は 0
[Rational(1, 2)] == [0.5]     # CRuby は true。直す前の意味論は false
```

## 調べたこと

比べ方 35 通り（`==`・`!=`・`===`、配列の `count`・`include?`・`index`・`rindex`・`delete`・`assoc`・`rassoc`・`-`・`uniq`、Hash の `value?`・`key`・`==`・
キー、Struct の `==`、`case/when` など）と、値の組 17 通りを総当たりし、CRuby と比べた。直す前は約 110 組が違い、すべて `evalBinOp` の `==`・`!=` を
通っていた。直した後の違いは 0（一致 502、意味論の対象外 93）。

## 決めたこと

- 比べ方は `evalBinOp` の中で直す（`numMixedEqE`）。配列の比較（`eqH`）・`count`・`delete` などはここを通るので、メソッドごとの分岐は足さない
- Rational は、Integer とは分母が 1 で分子が同じとき、Float とは `to_f` した値が同じときに等しい。Complex は、虚部が Integer の 0 のとき実部と比べる
- `2 ** -1` のように指数が負のリテラルなら、Rational を作るプログラムとして読む（`harness/ast.rb` の `num_node?`）。演算子がメソッドの呼び出しになり、
  `x + 1` や `x < 1` も動く
- 指数が変数の `2 ** n` は、文面から Rational とわからない。その Rational の `+`・`<`・`-@` などは、前は NoMethodError・TypeError・ArgumentError を出して
  いた。CRuby は計算するので、意味論の対象外にする。`==`・`!=` は計算する

## 使わなかった案

- 二項演算の計算（`binopO`）で先に Rational の計算へ回す: `binopM_int` など、右辺がどんな値でも成り立つ補題の主張を弱めることになる
- `count` と `delete` だけを直す: 同じ誤りが `include?`・`assoc`・Hash の `==` などに残る

## Spinel との違い

数だけの配列から Rational・Complex を探す形は、Spinel では見つからないか、生成した C のコンパイルに失敗する
（`tests/programs/num_object_equality_spinel_bugs.rb`）。ほかの形は CRuby と一致する。
