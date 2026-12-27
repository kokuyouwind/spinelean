# 2026-12-27 引数の数え方が受け手の値で変わるメソッドと、組み込みが呼ばない名前

main の全体チェックで、種を変えた検査（種 122716）が見つけた誤りの直し。どれも前からあったもので、意味論（Eval.lean）は変えない。

## 引数の数の例外

`x.m(…)` の引数が多すぎるとき、CountPass はクラスごとに CRuby で1つの値を試して、例外の文を決めていた。同じクラスでも値で変わるものがある。

| 式 | CRuby | 前の結果 |
| --- | --- | --- |
| `(1...1).last(:a, -1)` | `[]`（空の整数の Range は、引数を見る前に返す） | ArgumentError |
| `("b".."a").last(1, 2)` | expected 0..1 | expected 1 |
| `-12.digits(1, 2)` | Math::DomainError | ArgumentError |
| `(-3).chr(1, 2)` | RangeError | ArgumentError |

いくつかの値で試し、どれも同じ文になるときだけそのクラスを数える。残った `last`・`digits`・`chr` は、受け手のリテラルから結果が
決まるときのほかは、意味論の対象外で止める。

`{}.each_entry("ab")` は、回すまで例外にならない Enumerator を返すので、前から対象外で止めている。ファイルのクラスが `each_entry` を
定義していると止めずに ArgumentError にしていた。受け手がリテラルなら止め、`C.new` か self のほかは読まない（`each_with_index` も同じ）。

## 組み込みが呼ばない `nil?`

`xs.map(&v)` の v を確かめる補いの関数が `v.nil?` を呼ぶので、Object に自作の `nil?` があると、CRuby では呼ばれない本体が動いた。
ファイルが `nil?` を定義しているときは `v.is_a?(NilClass)` で確かめる。

## 対象外の印と method_missing

`method_missing` を持つ BasicObject の下のクラスには、`inspect` などを意味論の対象外で止める印を足す。MissingPass がその印も
`method_missing` に届く名前として数え、印と同じ名前のメソッドを足していた。印は数えない。

## 検査

見つけた形を `arg-error-check`・`core-class-check`・`core-base-check` の決まったプログラムに足した。
