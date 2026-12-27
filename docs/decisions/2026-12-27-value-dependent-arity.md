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
決まるときのほかは、意味論の対象外で止める。空でない整数の Range の `last` は、値を見て同じ例外にする。

`{}.each_entry("ab")` は、回すまで例外にならない Enumerator を返すので、前から対象外で止めている。ファイルのクラスが `each_entry` を
定義していると止めずに ArgumentError にしていた。受け手がリテラルなら止め、`C.new` か self のほかは読まない（`each_with_index` も同じ）。

## 組み込みが呼ばない `nil?`

`xs.map(&v)` の v を確かめる補いの関数が `v.nil?` を呼ぶので、Object に自作の `nil?` があると、CRuby では呼ばれない本体が動いた。
ファイルが `nil?` を定義しているときは `v.is_a?(NilClass)` で確かめる。

## 対象外の印と method_missing

`method_missing` を持つ BasicObject の下のクラスには、`inspect` などを意味論の対象外で止める印を足す。MissingPass がその印も
`method_missing` に届く名前として数え、印と同じ名前のメソッドを足していた。印は数えない。

## 単純なラムダの given

`f.call(*xs, k: 1)` で数が合わないとき、CRuby は `->(a) { }` のような単純なラムダでだけ、キーワードを数えずに given を1つ少なく言う。
`&b` を消す書き換えの前後で、この数だけが変わる。意味論はこの形を対象外で止めているので、`proc-check` は、書き換えた文面が
読めず、違いがこの数だけのとき、同じとみなす。

## puts と to_ary の順番

`puts w, [w], 4` で w のクラスが `to_ary` を定義しているとき、CRuby は1つ書くごとに次の値の `to_ary` を呼ぶ。ToAryPass は
先に全部の `to_ary` を呼んでから書いていたので、`to_ary` の中でも出力すると順番が入れ替わった。`to_ary` が配列のリテラルを返すだけの
ときのほかは、1つずつ書く補いの関数に書き換える。受け手のある `puts` と、`$stdout`・`$>` を使うファイルは読まない。

## 組み込みのクラスを2回開いたとき

`class Integer` を2回開き、後の本体で `yield` するメソッドを足すと、`4.thrice { }` が NoMethodError になった。評価器は数の値への
ブロックつきの呼び出しを組み込みのメソッドとしか見ないので、`ast.rb` が、足したメソッドの名前なら直接の呼び出しに読む。その名前を
最初の本体からだけ集めていた。全部の本体から集める。

## 自分を含む配列の inspect

自作の `inspect` があるファイルで `a << a; p a` とすると、`p` の代わりの補いの関数が終わらなかった（PR #598 から）。CRuby と同じく、
いま表示している配列と Hash を覚えておき、もう一度出てきたら `[...]`・`{...}` にする。`class S < String` に `inspect` があるとき
`[S.new("q")].to_s` が自作の `inspect` を呼ばない誤り（これも PR #598 から）も直した。

## 検査

見つけた形を `arg-error-check`・`core-class-check`・`core-base-check` の決まったプログラムに足した。
`puts` と `to_ary` の順番は tests/programs/to_ary_puts_order.rb で比べる。自分を含む配列は、書いている値を覚えておき `[...]` にする。
2回開く形は tests/programs/open_integer_twice.rb、自分を含む配列は `core-base-check` で比べる。
`source_rewrite_core.rb` か `source_rewrite_implicit.rb` を変えた PR では、`core-base-check` も流す（PR #598 の誤りはここで漏れた）。
