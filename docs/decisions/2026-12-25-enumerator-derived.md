# Enumerator から作った Enumerator を続きから進める（2026-12-25）

## 決めたこと

`e.with_index`・`e.each_with_index`・`e.each_slice(n)`・`e.each_cons(n)`・`e.cycle` に `next`・`peek`・`feed`・`rewind`・`size` などを呼ぶ形を読む。
e は `Enumerator.new { … }`。書き換えは `harness/source_rewrite_cursors.rb` の `CursorPass`（[2026-12-25-enumerator-cursor.md](2026-12-25-enumerator-cursor.md)）に足した。`Eval.lean` は変えない。

- もとの Enumerator の続き（Fiber）を1つずつ進めながら、番号を付ける・まとめるオブジェクトを置き、それを続きに持つ Enumerator に置き換える。重ねても（`e.with_index.each_slice(2)`）同じ形になる
- 置き換えるのは、`next` などの受け手に直接書いたものと、変数に入れて `next` などを呼ぶもの、そのもとになるものだけ。ほかは意味論の Enumerator のままで、
  `next` に届いたら、前と同じく対象外で止まる。選び損ねても違う値にはならない
- `feed` を呼ぶファイルでは、配列から作る同じものと、文字列の `each_byte`・`each_char` も置き換える

CRuby に合わせたところ:

- `rewind` は、もとの Enumerator も巻き戻す
- `each_slice` のブロックが例外を起こし、もとの本体がそれを rescue して続けると、次の値は同じ配列に足される（空に戻すのは、ブロックが終わった後）
- `cycle` は、`y.yield(1, 2)` の2つの値を配列1つにまとめて渡す。ブロックの値（`feed` の値も）は、もとの `y.yield` には返さない
- `peek` の値は写し。書き換えても次の `next` は変わらない（もとの `Enumerator.new` の `peek` も、2つ以上の値のときに同じ誤りがあったので直した）

`lazy` のあるファイルでも、`o.each_slice(2).lazy` のようにいつも1つずつ渡すものだけなら、`y.yield(1, 2)` の値の数を保って読む。

## 読まないもの

- 作った Enumerator を引数やメソッドの値で渡してから `next` を呼ぶ形（動いたら対象外）
- `size` のある Enumerator から作った `each_slice`・`each_cons`・`cycle` の `size`（動いたら対象外）
- `each_byte` で回している途中で変わる文字列（動いたら対象外）

## 効果

Spinel のテストで、途中で対象外だった3本が最後まで一致した（`enumerator_derived_feed`・`enumerator_endless_regroup`・`enumerator_yield_no_values`）。
`Enumerator.new` のある 123 本で、減りはない。
