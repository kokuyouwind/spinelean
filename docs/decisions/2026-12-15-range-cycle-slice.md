# Range の cycle、slice_before・slice_after と、Enumerator を返す形の数え方（2026-12-15）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続きで、
docs/coverage/features.md の Range の「未・一部・数えられず」から選んだ。範囲はユーザーの「実装範囲はおすすめで進めてよい」
（2026-12-02）に従って決めた。

## 数え方の直し（harness/feature_coverage.rb）

Range の「数えられず」の多く（`each_slice`・`each_cons`・`chunk`・`chunk_while`・`slice_when`・`slice_before`・`slice_after`・
`cycle`・`lazy`・`to_h`）は、意味論が扱えないのではなく、試し書きの作り方が足りなかった。

- 値が Enumerator なら、出力 `#<Enumerator: ...>` に中身が出ないので捨てていた。Proc を `.call(1)` で包むのと同じく、`.to_a` で包む。
  ただし引数もブロックもない `x.find` などの Enumerator は `x.to_a` と同じで、メソッドを試したことにならないので包まない
  （`Enumerator::Lazy` は包む）
- ブロックの形を、引数なし・同じ種類の引数のほかに、ほかの種類の引数の最初のもの（`each_slice(2) { }`・`cycle(2) { }`）でも作る
- ブロックの種類に、組を返す `{ |v| [v, v] }`（`to_h`）を足す。先の2つが CRuby で動かないときだけ使う
- ブロックが呼ばれたかの確かめを、`.to_a` で包んだあとにする（`chunk_while { }` などは包むまでブロックを呼ばない）

この直しは Range 以外のクラス（Array・Hash・Enumerator など）の行も変える。数えられる試し書きが増えるので、割合が下がる行もある。

## 足すもの

| 呼び出し | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| `r.cycle(n) { |v| }`・`r.cycle { }` | 1周目は `each` の要素をためながら渡し、残りはためた要素を `n - 1` 周（n を省くか nil なら止まらない。break で抜ける）。n が 0 以下・空の Range なら nil | `enum_cycle`（Range は自分の cycle を持たない） |
| `r.cycle(n)`（ブロックなし） | `cycle` と n を覚えた Enumerator（`to_a`・`first(k)`・`each_slice` などで回せる） | `RETURN_SIZED_ENUMERATOR`（引数を調べる前） |
| `x.slice_before(pat).to_a`・`x.slice_before { |v| }.to_a` | `pat === v`（かブロック）が真の要素の前で区切った配列の配列 | `slicebefore_ii` |
| `x.slice_after(pat).to_a`・`x.slice_after { |v| }.to_a` | 真の要素の後ろで区切る | `sliceafter_ii` |

`slice_before`・`slice_after` は `chunk_while`・`slice_when` と同じく `harness/ast.rb` が `.to_a` をつけた形だけを内部のメソッド
`%slice_before`・`%slice_after` に読む（`to_a` がすぐ全部を回すので、ブロックと `===` を呼ぶ順は CRuby と同じ）。本体は Enumerable の
どのクラスにも写したので、Array・Hash でも読める（Hash は組の配列を渡す）。`cycle` は Range だけ（Array は自分の `rb_ary_cycle` を持ち、
周ごとに配列を読み直すので手順が違う）。

意味論の対象外にしたもの: Integer でも nil でもない `cycle` の n（`NUM2LONG` の変換）、`slice_before(nil)`（CRuby は nil の `call` を
呼んで NoMethodError）。`harness/ast.rb` が読まないもの: `.to_a` をつけない `slice_before`・`slice_after`（Enumerator のまま使う形）、
`&:sym` を渡す形、ブロックの中の break・return（CRuby ではブロックが Proc になる）。

## 入れなかったもの

- `lazy`: `Enumerator::Lazy` は `map`・`select` などをつないだときに要素ごとに順に呼ぶ（呼ぶ順が Enumerator と違う）ので、`lazy.to_a`
  だけを読み替えるのでなく、Lazy の値を意味論に入れるときにまとめて足す
- 引数つきでブロックなしの `min_by(n)`・`max_by(n)`（Enumerator）と、ブロックつきの `min_by(n)`・`max_by(n)`（`rb_nmin_run` の順）
- `to_set { }`（`Set.new` のブロックがまだない）、ブロックつきの `sort { |v| v }`（docs/decisions/2026-12-13-range-minmax-n.md）
- `%`（ArithmeticSequence の inspect を Spinel が配列で出す。下書き reports/2026-12-04-arith-seq-array.md）

## Spinel との差

試した範囲（tests/programs/range_cycle_slice.rb、harness/range_more_check.rb の固定シード 1）では、Spinel は CRuby と一致した。
features.md の `chunk_while`・`slice_when` が「Spinel で動かず」になるのは、試し書きの引数1つのブロック `{ |v| v }` を Spinel が
断るためで、既知（reports/2026-12-03-slice-when-one-param.md）。

凍結した定理の主張は変えていない。
