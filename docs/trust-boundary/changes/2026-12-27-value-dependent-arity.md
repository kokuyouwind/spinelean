# 引数の数え方が受け手の値で変わるメソッド（2026-12-27）

決定の記録: docs/decisions/2026-12-27-value-dependent-arity.md

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

変わらない。`last`・`digits`・`chr` に引数を渡しすぎた呼び出しのうち、受け手の値で結果が変わりうるものは、対象外で止める。

## 信頼する基盤

`harness/ast.rb` と、書き換えの CountPass・MissingPass・BlockArgumentPass・ToAryPass を直した。ToAryPass は `puts` を、1つ書くごとに次の `to_ary` を呼ぶ補いの関数に書き換える。
2回以上開いた Integer・Float・String のブロックつきの呼び出しは、全部の本体の名前を見て読む。自作の `inspect` を呼ぶ補いの関数は、
自分を含む配列と Hash で止まる。
