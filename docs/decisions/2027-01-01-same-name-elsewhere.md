# 関係のないクラスに同じ名前のメソッドがあるときの誤りと、undef の後の remove_method（2027-01-01）

正規表現の作業中に流した `harness/rewrite_mix_check.rb`（種 655101）で、main に前からある違う値が2つ見つかった。
同じ種類の誤りを探すために、テストプログラム集と `harness/rewrite_found.rb` のプログラムに「呼んでいる組み込みのメソッドと同じ名前のメソッドを持つ、使わないクラス」を1つずつ足して比べ、
もう1つ見つけた。直しの確かめ（種 77001〜77003）でさらに3つ見つかった。どれも前からあった誤りで、読む側（`harness/`）だけで直した。

## 自作の each が値を2つ渡すクラスの min_by などに lambda を渡す

```ruby
class Other
  def min_by(a = 0) = a
end
class Pairs
  include Enumerable
  def each = yield(1, 2)
end
Pairs.new.min_by(1, &->() { 5 })   # CRuby は [[1, 2]]。意味論は ArgumentError
```

CRuby の `min_by`・`select`・`find`・`sort_by`・`group_by`・`partition` などは、値を2つ渡す each では、lambda もただの proc のように呼ぶ。
書き換えは lambda をブロックに直すが、ファイルのどこかに同じ名前の定義があると、`Pairs.new` が自作のメソッドを呼ぶものと見て飛ばしていた。

決めたこと: 同じ名前の定義がどれも `Pairs` でない自作のクラスのもの（上のクラスを書かず、じかに書いた定義）なら、`Pairs.new` への呼び出しは組み込みのものとして読む。

## 値を2つ渡す Enumerator に、`*xs` や必須でない引数のあるブロックを渡す

```ruby
class Other
  def select!(a = 0) = a
end
{ a: 1, b: 2 }.select!.each { |*pair| pair.last > 1 }   # CRuby の pair は [:a, 1]。意味論は [[:a, 1]]
```

`select`・`reject`・`filter`・`keep_if`・`delete_if` と `!` のつくもの、`each_with_index` などが返す Enumerator は、値を2つ渡すことがある。
同じ名前の自作のメソッドがあると、受け手を「値を1つ渡すもの」と見ていた。

決めたこと: 同じ名前の自作のメソッドがあるときは、渡す値の数がわからない受け手として扱う（読まないか、対象外で止まる）。

## undef した後に定義し直して、remove_method する

```ruby
class A < P
  undef f
  def f = 1
  remove_method :f
end
A.new.f   # CRuby は P の f。意味論は NoMethodError
```

`undef f` は NoMethodError を出す `def f` に書き換える。`remove_method :f` は後の `def f` だけを消していたので、`undef` の代わりの `def` が残っていた。

決めたこと:

- 同じ本体にあれば、前の `undef` の代わりの `def` も消す。別の本体にあれば、上のクラスを呼ぶ `def f(...) = super` を置く
- 取り消した後に定義がないまま `remove_method` するもの（CRuby は NameError）は、書き換えない

## method_missing に置いた size を、each_slice が呼ぶ

method_missing は、ファイルが呼ぶ名前ごとの def に書き換える。ほかのクラスのために `x.size` が書いてあると、method_missing を持つ Enumerable のクラスにも、NoMethodError を出す `size` が足される。
`each_slice` と `each_cons` は受け手が `size` を持つときだけそれを呼ぶので、足した `size` が例外を出していた。

決めたこと: `each_slice` か `each_cons` があるファイルでは、`size` を足す書き換えをやめる。

## 例外の中身と、組み込みのクラスに足した `@x`

例外クラスの中身は、前の段が `@__sr_error` という変数に置く。Hash などに `@x` を足すファイルでは、後の段が `instance_variable_get(:@__sr_error)` も「表に持つ値かもしれない」呼び出しに書き換え、
`harness/ast.rb` が例外の中身と見分けられなくなって NoMethodError になっていた。

決めたこと: `@__sr_` で始まる変数を読み書きする呼び出しは書き換えない。

## ほかのクラスに `def self.new` があるときの、Hash.new のブロックの break

`Hash.new { |_, k| break :gone }` のブロックは、`h[k]` で動くときに LocalJumpError を投げる。書き換えは、呼び出しの後まで残るブロックの `break` を `raise` に直す。
ほかのクラスに `def self.new` があると、`Hash.new` もその定義を呼ぶと見て、ブロックは残らないものとしていた。意味論の LocalJumpError は rescue に届かず、プログラムが終わっていた。

決めたこと: 受け手が組み込みのクラスの定数なら、ファイルの同じ名前の定義を見ない。
