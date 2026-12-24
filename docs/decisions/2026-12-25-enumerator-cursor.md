# 途中から続けて進める `Enumerator.new` を読む（2026-12-25）

## 決めたこと

[2026-12-24-enumerator-new.md](2026-12-24-enumerator-new.md) の書き換え（GeneratorPass）は、本体を `yield` に直したクラスにする。意味論の
`Enumerator#next` は初めから回し直すので、本体に出力や代入があると `next` を使えず、値を使う `y.yield` や `ensure` も読めなかった。

そこで、GeneratorPass が読めない `Enumerator.new` があるファイルでは、本体を Fiber にする（`harness/source_rewrite_cursors.rb` の CursorPass）。
Fiber は [2026-12-24-fiber.md](2026-12-24-fiber.md) の書き換えが読むので、`Eval.lean` は変えない。

```ruby
e = Enumerator.new { |y| puts "a"; y << 1 }
# → e = Enumerator__sr_Body.new(-> { Fiber.new { puts "a"; Fiber.yield([1]) } }, nil).to_enum(:each)
```

| 書き方 | 読み方 |
| --- | --- |
| `e.each`・`map`・`first` など | 代わりのクラスの `each` が、新しい Fiber を1つずつ進めて、受け取った値を `yield` で渡す。`yield` の値を `resume` で本体に返す |
| `e.next`・`peek`・`next_values`・`feed`・`rewind` | 覚えている Fiber を1つ進める関数に替える。`e` のもとのオブジェクトは、印を立てて `each` を1度呼び、自分を渡させて得る |
| `rescue StopIteration => ex` の中の `ex.result`、`loop { e.next }` の値 | 終わった本体の値を大域変数に覚えておく |
| 本体の `rescue`・`ensure` | ブロックの例外は `Fiber#raise` で `y << v` のところに起こし、`break` は `Fiber#kill` で `ensure` を動かす |
| `y.yield(1, 2)`・`y.yield` | 配列1つにまとめて渡す。まとめずに渡すメソッド（GeneratorPass の RAW）のブロックは、初めにその配列を元の数に戻す |
| `xs.zip(e)` | `e` から、`xs` の長さまでを配列に取り出す |
| `Enumerator.new(n)` の `size` | 引数を覚える。`each_slice`・`each_cons` は、CRuby が `size` までに縮めるので、対象外で止める |

はじめの案は、本体を Proc にして `y` の代わりのオブジェクトを渡す形だった。意味論の `Enumerator` は、`each` が `yield` で値を渡すことを求めるので、
Proc の中から渡す形は読めない。Fiber なら、`yield` は `each` の中だけにある。

## 対象外で止めるもの

- `e.lazy` など、`Enumerator.new` から作った Enumerator の `next`。`e.with_index`・`e.each_slice(2)` などは別に読めるようにした（[2026-12-25-enumerator-derived.md](2026-12-25-enumerator-derived.md)）
- `y.yield` の値を使う本体を、`to_a` など、ブロックの値を CRuby の中で決めるメソッドで回すこと
- `y << v` の値（`Enumerator::Yielder`）の表示と、クラスを見ること。`p e.each { … }.class` だけは読む
- 3つ以上の値（か0個）を渡された `&:f`、もとの数がわからない受け手の `{ |*r| … }`

`y` を変数や配列に入れる形、`y.to_proc`、`map(&y)` は、これまでどおり読まない。

## 見つけて直した誤り

- `Enumerator.new` の本体で正規表現を当てて、外で `$1` を読むと、意味論では `nil` になっていた（前からある GeneratorPass の誤り）。そういうファイルは読まないことにした
- `loop { e.next }` の値が `nil` になっていた。CRuby は本体の値を返す
- `Enumerator.new(1) { … }.each_slice(2)` は、CRuby では1つずつになる。ランダムな差分テストで見つかった

## 確かめ方

- `harness/generator_check.rb --kind cursor`（`make check` の `generator-check`）: 本体の文と使い方をランダムに組み合わせて、CRuby と比べる
- `tests/programs/enumerator_cursor.rb`: CRuby・Spinel・意味論が一致する
- `harness/source_rewrite_check.rb`: 書き換えの前後を CRuby で動かして比べる

約 4,000 本のランダムなプログラムで違いはない。`feed` の値を消さない、`break` で `ensure` を動かさない、`peek` の値を捨てる、ブロックの例外を本体に渡さない、
まとめた値を元に戻さない、というわざと入れた5種類の誤りは、どれも `make check` の本数（150 本）で見つかる。

## Spinel のテスト

書き換えた文面が変わった 103 本を、前と比べた。新しく 19 本が読めるようになり、12 本が期待どおり、7 本は途中で対象外になる。読めなくなったものと、違う結果になったものはない。

`Hash#update` のブロックだけが理由で読めない 8 本も調べた。ふつうの `update { |k, a, b| … }` は前から読めていて、残っているのは、まとめている途中で同じ Hash を
書き換えたり凍結したりするもの。書き換えでは順番と例外を写せないので、そのままにする。
