# 変換の名前に答えるクラスの `==`（2026-12-27）

`[1] == x` は、x が Array でないとき、x が `to_ary` に答えるかを尋ね、答えれば `x == [1]` を呼ぶ。String は `to_str`、Hash は `to_hash` を
尋ねる。答えは `respond_to?` と `respond_to_missing?` の定義でも決まる。

```ruby
class K
  def respond_to_missing?(n, all = false) = n == :to_ary || super
  def ==(o) = true
end
p([1] == K.new)   # CRuby は true。前は、意味論が false を出した
```

意味論は、変換のメソッドを定義していないクラスの答えをいつも「ない」とする。`respond_to?`・`respond_to_missing?` は、読む前に
`RespondPass` が別の名前に変えるか、`MissingPass` が消していたので、答えが失われて違う値になっていた。

## 決めたこと

- `==` か `<=>` を定義したファイルでは、`respond_to?`・`respond_to_missing?` が `to_ary`・`to_str`・`to_hash` のどれにも答えないと文面から
  決まるときだけ、この2つの段が書き換える。決まらなければ書き換えないので、そのファイルは読めない
- `==` を別の名前に変える `OperatorPass` も、同じ条件で断る。残った `==` は、読む側がそのまま断る
- 比べるメソッドがなければ、呼ばれるのは `Object#==` で、答えによらず false なので、今までどおり読む

正しく読むには、意味論の `==` が答えを尋ねる必要がある。読む側だけでは、`==` を呼ぶ組み込みのメソッド（`include?`・`index` など）の全部に
同じ場合分けを足すことになるので、しない。

## 確かめ方

`make implicit-method-check` に `--kind answer` を足した。`==` と答え方をランダムに選んだクラスを、配列・文字列・Hash の左右に置いて比べる。
直す前の書き換えでは違いが出て、直した後は種 1〜5 の 400 本ずつで違いがない。
テストプログラムは `tests/programs/answered_equality.rb`（答えないクラスの `==` が呼ばれないこと）。
