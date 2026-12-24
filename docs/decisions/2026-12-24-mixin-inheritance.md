# Enumerable・Comparable を include したクラスの継承（2026-12-24）

`include Enumerable`・`include Comparable` したクラスは、継承することも、ほかのクラスを継承することもできなかった。どちらも読めるようにした。

```ruby
class Round
  include Enumerable
  def each; yield @first; yield @second; self; end
end
class FinalRound < Round          # sum・map などを受けつぐ
  def each; yield @first; yield @second; yield @bonus; self; end
end
class Ranked < Size; include Comparable; end   # <=> は上のクラスのもの
```

## 認めるもの（`ClassDef.ok`）

認めるクラスが増えるだけで、前に認めていたクラスの扱いは変わらない（`ok`・`methodsIn`・`register` の新しい条件は、どれも継承と
Comparable・Enumerable が重なるときだけ効く）。

- Comparable: 上のクラスが include していれば、`==`・`!=` を定義せず、もう1度 include しないクラスは継承できる。下のクラスで include するなら、
  `<=>` は本体・モジュール・上のクラスのどれかにあり、上のクラスは `==` を持たない
- Enumerable: 上のクラスが include していれば、もう1度 include しないクラスは継承できる。`each` を定義し直すなら、前からの条件
  （`MethodDef.enumEachOk`）を満たすもの。`size` は新しく定義しない（`each_slice`・`each_cons` の値が `size` で変わるため）。本体のメソッドが `yield` の値を
  使うなら、上のクラスにも値を合わせた本体が写してあること。下のクラスで include するなら、`each` は上のクラスのものでもよい

## メソッド表と印

継承は、上のクラスのメソッドを `C#m` の名前で写す前からの仕組みのまま。`Enumerable` の本体は `self.each` を呼ぶので、写すだけで、書き直した `each` を使う。
変えたのは次の3つ。

- **Comparable のメソッドは作り直す**（`inheritMethods`）。`comparison of FinalRound with 3 failed` のように、例外のメッセージにクラスの名前が入るため
- **例外のメッセージに出すクラスの名前を確かめる**（`cmpClassE`・`exactClassE`）。`is_a?` だけでは、下のクラスのオブジェクトにも上のクラスの名前を出してしまう。
  ちょうどそのクラスでなければ、意味論の対象外にする
- **include の印 `HeapObj.incl` を下のクラスにも置く**（`inheritedMixins`）。`==` を呼ぶかどうかと `respond_to?` は、この印で決まる。`respond_to?` の判定に
  条件を足す案は、前からある補題 `respond_to_undefined` に前提を足すことになるので採らなかった

Comparable のクラスを継承したクラスは、上と同じくヒープに置く（`==` が同一性を見るため）。

## `&:sym`

`xs.map(&:name)` は `map { |x| x.name }` に読むが、`include Enumerable` したクラスがファイルにあると、同じ名前の自作のメソッドがあると見なして読まず、
意味論の対象外で止まっていた。その名前が Enumerable からもらったものだけで、`each` がどれも値を1つだけ渡すなら、読むようにした。値が2つ以上なら
CRuby の `&:sym` は2つ目を `sym` の引数にするので、配列リテラルを渡す `yield`（書き換えの結果かもしれない）があるときも読まない。

## 見つけた誤り

- 演算子の書き換え（`OperatorPass`）が、`def <(o)` を持つモジュールか上のクラスと `include Comparable` が重なるとき、先に見つかる Comparable の `<` ではなく
  自作の `<` を呼んでいた。そういうファイルは書き換えないようにした（読めないと知らせる）
- **直していない**: 変数に入れた配列の `min`・`max` は、CRuby では `いまの最小 <=> x` を呼ぶ。配列リテラルに直接書いた `[a, b].min` は `x <=> いまの最小`。
  意味論はどちらも後のほう。`<=>` が出力をするか、`a <=> b` と `b <=> a` の符号が逆にならないときだけ、値や出力が変わる。配列リテラルかどうかを AST で
  見分ける必要があるので、別に扱う。`minmax` も、CRuby は `max` を先に計算する

## 確かめたこと

- 乱数のテスト `harness/generator_check.rb --kind mixin`（2・3段の継承、include の場所、定義し直したメソッド）: 21,300 本で CRuby と違いなし
- Spinel のテスト: 新しく 12 本が一致、不一致 0、一致が減ったもの 0
- `tests/programs/mixin_inherit.rb`・`final_round.rb` は CRuby・Spinel・意味論で一致

## まだ読めないもの

Enumerable のクラスの、ブロックなしの `each_with_index`・`each_slice(2)`。上のクラスにある `==` と `include Comparable` の組み合わせ。`undef` で消したもの。
