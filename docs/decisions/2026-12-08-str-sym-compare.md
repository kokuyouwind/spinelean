# String の `<`・`<=`・`>`・`>=` と、Symbol の比較・Symbol の配列の sort・min・max（2026-12-08）

## 背景

String の `<` などと Symbol の `<` などは、どちらも Comparable が `<=>` を使って定義する比較で、意味論では対象外にしていた。
Spinel のテストでは String の `<`・`>` で2件、Symbol の配列の `sort`・`max` で止まるものがあった（`make coverage` の1件ごとの分類）。
範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 決めたこと

- **String の `<`・`<=`・`>`・`>=`**（`strBinOp`）: 右辺が String なら `strBefore`（`rb_str_cmp` と同じ辞書順）で比べる。
  書き換えできる String はこれまでどおり `binopO` が中身を読んでから渡す。右辺が String でない値（数・nil・Symbol など）なら
  `String#<=>` が nil を返すので ArgumentError「comparison of String with X failed」。右辺がオブジェクト（配列・Hash・
  ユーザーのクラスなど）は、CRuby が相手の `<=>` を呼ぶ（`rb_invcmp`）ので意味論の対象外のまま
- **Symbol の `<`・`<=`・`>`・`>=`**（`evalBinOp`）: 右辺が Symbol なら名前を `strBefore` で比べる（`sym_cmp` は名前の
  `rb_str_cmp`）。ほかの値は ArgumentError。組み込みのクラスは開けない（`harness/ast.rb`）ので、`Symbol#<=>` を書き換えられる心配はない
- **Symbol の配列の `sort`・`min`・`max`**（`strRefSortO`・`strRefPickO` の、要素が String でないときの道）: 要素がどれも
  Symbol なら、名前と要素の組（`symPairs?`）を String の配列と同じ `keySort strBefore`・`strPairsMin`・`strPairsMax` に渡す。
  同じ名前の Symbol は同じ値なので、CRuby の並べ方が安定でなくても結果は1つに決まる（`strPairsTie` は偽）
- **String の Range の `count(v)`**（`srangeSend`）: Enumerable#count と同じく、要素を順に作って `e == v` の数を数える。要素は
  String なので、String でない値とは等しくない。端のない Range（CRuby は終わらないか TypeError）と、`v` がオブジェクト
  （書き換えできる String など。ヒープを読まない計算なので）は意味論の対象外。Spinel のテスト `issue_3102.rb` がこれと
  `s < "c"` を使う
- ArgumentError のメッセージの相手は `rb_cmperr` と同じ書き方にする（`cmpRepr`。fixnum の範囲の Integer・Float・Symbol・nil・
  true・false は `inspect`、ほかはクラスの名前。Expr の版 `cmpReprE` と同じ）
- `arraySendO` の場合分けは変えていない（場合を増やすと既存の simp の証明が heartbeats を超えるため。PR #195 の記録）

## Spinel との違い

Symbol と Symbol でない値の比較（`:a < 1`）で、Spinel は ArgumentError のメッセージを「comparison of String with 1 failed」にする
（CRuby は「comparison of Symbol with 1 failed」）。例外のクラスは同じ。Spinel のバグとして非公開の Artifact に
reports/2026-12-08-symbol-cmperr-says-string.md を下書きした。テストプログラムにはこの形を書いていない。

## 入れなかったもの

- Symbol と String の混ざった配列（CRuby は ArgumentError。意味論の対象外のまま）
- `sort_by`・`min_by` などのキーが Symbol のもの、Symbol の `between?`・`clamp`
- 右辺がオブジェクトの String の比較（上のとおり）

## 凍結した定理

主張は変えていない。意味論の変更は `strBinOp`・`evalBinOp` の比較の場合、`srangeSend` の `count(v)` と、`strRefPickO`・`strRefSortO` の対象外にしていた道に
Symbol の場合を足したことだけで、凍結した定理はこれらに依らない。
