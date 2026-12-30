# 値を2つ渡す Enumerator の `count(&b)` と、同じ名前の定数の探し方を直す（2026-12-31）

main の全体チェック（12/31 4:23 JST、種 123104）で、書き換えの後に違う値になる形が3種類、直しを確かめる途中で1種類見つかった。どれも読む側（`harness/`）だけで直した。

## 値を2つ渡す Enumerator

`BlockPass` は `r.count(&b)` を `r.count { |x| b.call(x) }` に書き換える。`filter_map`・`any?`・`uniq`・`take_while`・`find_index` なども同じ。
`r` が `{ a: 1 }.select`・`to_enum(:gen)`・`Enumerator.new { |y| y.yield 1, 2 }` のように値を2つ渡す Enumerator だと、`b` の2つめの引数が nil になっていた。

- 決めたこと: そのような Enumerator がありうるファイルでは、この書き換えをやめる。`|*x|` で受けて渡し直す案は、値が1つの配列のときと区別がつかないので取らない
- `select`・`reject`・`delete_if` などは、ブロックなしの呼び出しがあるときだけ数える。ブロックつきなら Enumerator はできない

## 同じ名前の定数

`C::V` の `C` を、書き換えの側では、クラスの path（`A::B` なら `A::B`・`A`・トップレベル）の順に探していた。CRuby が探すのは、文面で囲むクラスとモジュール、
次に継承と include の順なので、次の形で違う `C` を選んでいた。

- `class ::D` をほかのクラスの中に書く（外側の入れ子が見える）
- `class A::B` と書く（`A` は見えない）
- 上のクラスや include したモジュールの中に、同じ名前がある

決めたこと: 探す順を文面の入れ子にし（`ClassVariablePass#lexical`）、最初の名前が見つかったところで決める。その中に続きの名前がなければ書き換えをやめる。
トップレベルで見つかっても、継承や include で先に見つかる名前があれば書き換えをやめる。クラス変数・`const_missing`・値の定数・ない定数の段も同じ関数を使う。

## Range の `each`・`reverse_each` の size

- `Fiber` などのために Enumerator の `size` を読み替えるファイルでは、Enumerator が自作の本体かを、2度途中まで回して見分ける。`(1.5..5).reverse_each` は
  回すだけで例外になるので、size の例外（終わりのクラスを言う）が、回したときの例外（始まりのクラスを言う）に変わっていた。回して例外になるものは、
  組み込みの Enumerator とみなす
- 端が数でない Range（`nil..nil`・`:a..`・`1r..3` など。`library_sources/range_values.rb`）の `each.size`・`reverse_each.size` は、例外になるはずのものも nil になっていた。
  書き換えが足す Enumerator の size のブロックは nil しか読めないので、例外になる形は対象外で止める

## 書き換えの印と比べる向き

例外の `receiver` と Thread の `value` を読む書き換えは、利用者の値が印（`:__sr_env` など）かを `値 == 印` で見ていた。`Comparable` を include して `<=>` を
定義したクラスでは、利用者の `<=>` が印を受け取って NoMethodError になる。`印 == 値` にすると Symbol の `==` が動き、利用者のコードは動かない。

## 検査

- 見つけた形を `harness/rewrite_found.rb` に足した
- `namespace-check` は、書き換えた後のプログラムが意味論の対象外で止まると「違う値」と数えていた。そこまでの出力が同じなら違いとせず、本数を別に出すようにした
- `harness/pr_checks.rb` の表に、`source_rewrite_splat.rb` には `block-delivery-check`、定数とクラス変数の段には `namespace-check` を足した
