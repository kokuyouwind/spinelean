# 定義し直した include?・Struct の each_pair・Time の名前の誤りを直す（2027-01-01）

main の全体チェック（1/1 4:23 JST、種 10104 と 11104）で、違う値になる形が3つ、直しの確かめ（種 83）でもう1つ見つかった。どれも前からあった誤りで、読む側（`harness/`）だけで直した。

## `==` と `include?` の両方を定義し直した、配列の下のクラス

```ruby
class A < Array
  def ==(o) = o == 1
  def include?(x) = :own
end
[A[3], 5].include?(A.new)   # CRuby は true
```

組み込みの `include?`・`member?`・`index` は、配列の要素の `==` を前から呼ぶ。書き換えは、その呼び出しを、足した `==` を呼ぶ関数に書き出している。
ところが、同じ名前（`include?`）も定義し直していると、書き出しを丸ごと飛ばしていた。

決めたこと: 呼び分ける関数の、組み込みの値の枝でも、同じ関数を呼ぶ。`member?` には `include?` と別の関数を使う（String は `member?` を持たない）。

## Struct の each_pair の組を、引数2つの lambda に渡す

```ruby
def seek(e, &b) = e.find(&b)
seek(S.new(1, 2).each_pair, &->(k, v) { v == 2 })   # CRuby は [:b, 2]。意味論は ArgumentError
```

CRuby の `find`・`detect`・`map`・`collect` は、この Enumerator の組を、必須の引数が2つの lambda には2つに分けて渡す。
受け手が文面からわかる形は前から止めていたが、引数で受け取る形を止めていなかった。

決めたこと: Struct のブロックなしの `each_pair` がファイルにあれば、受け手が Enumerator のとき意味論の対象外で止める。
正しく読むには `Eval.lean` を変える必要があるので、ここでは止めるだけにする。

## `Time` の名前が `Time::v` になる

`Time` の代わりのクラスは `Time__sr_v` という名前で、表示するときに `Time` に戻す。モジュールの中のクラスを外に出す書き換えが、先に
`__sr_` を `::` に戻すので、両方あるファイルでは `Time::v` と出ていた。

決めたこと: 代わりのクラスがあるファイルでは、大文字の前の `__sr_` だけを `::` に戻す（外に出したクラスの名前は大文字で始まり、`Time__sr_v` は残る）。

## モジュールの inspect を、クラスを開き直して後から上書きする

```ruby
class L; include M; end   # M は inspect を持つ
p L.new                   # CRuby は M の inspect。意味論は #<L>
class L
  def inspect = "l"
end
```

`MixinInspectPass` は、include したクラスに、モジュールの inspect を呼ぶ inspect を置く。クラスのどこかに自分の inspect があれば置かないので、
後で開き直して足す形では、それまでの表示が違っていた。

決めたこと: include より後に開き直した本体の inspect は数えず、置いたものを上書きさせる。その inspect が `super` を呼ぶときは、読まない。

## ブロックの渡し方の検査が重なる形

`make.map(&f).find(&g)` のように、受け手の呼び出しにも検査を足すときに、外側が受け手を入れた一時変数の代入を、内側の書き換えが消していた
（レビューで見つかった）。

決めたこと: 一時変数に入れた式の書き換えは、その代入の右辺に入れる（`BlockDeliveryPass#capture`・`#edit`）。
