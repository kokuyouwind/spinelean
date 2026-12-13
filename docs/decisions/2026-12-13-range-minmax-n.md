# Integer の Range の min(n)・max(n)、ブロックつきの min・max・each_entry（2026-12-13）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続きで、
docs/decisions/2026-12-12-range-methods.md の「入れなかったもの」から選んだ。範囲はユーザーの「実装範囲はおすすめで進めてよい」
（2026-12-02）に従って決めた。

## 足すもの

| 呼び出し | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| `min(n)`（ブロックなし） | `first(n)` と同じ | `range_min` が `range_first` を呼ぶ |
| `max(n)`（ブロックなし） | `rb_ary_new2(n)`（負なら ArgumentError）のあと、`reverse_each` で n 個まで集める。Integer の Range では `last(n).reverse` と同じ | `range_max` |
| `min { |a, b| }`・`max { |a, b| }` | Enumerable の `min_ii`・`max_ii`: `each` の順に `yield(要素, いまの値)` を `rb_cmpint` で符号にして入れ替える。ブロックの値が nil なら ArgumentError | `range_min`・`range_max` が `rb_call_super` |
| `each_entry { |v| }` | `each` の値を1つずつブロックに渡し、自分を返す | `enum_each_entry` |

`min`・`max` は始まり・終わりが nil の Range の RangeError を CRuby と同じ順に調べる（ブロックつきの呼び出しは Float・String の Range
からも来る。`frangeBlockFallback`）。

意味論の対象外にしたもの: Integer でない n（`NUM2LONG` の変換）と `2^24` 以上の n（`rangeFirstM` と同じ）、数の引数とブロックの両方を
渡す `min(n) { }`・`max(n) { }`（`rb_nmin_run` がブロックを呼ぶ順は、バッファを詰めて選ぶ手順による）、ブロックなしの `each_entry`
（Enumerator）、端が Integer でない Range の `min(n)`・`max(n)`。

## 入れなかったもの

- ブロックつきの `sort`（Range・Array・Hash・Enumerator のどれも）: CRuby 4.0.4 の `ruby_qsort` は、C ライブラリに `qsort_r` があれば
  それを使う（util.c）。ブロックを呼ぶ順と、比べ方が一貫しないブロック（`sort { |v| v }` など）の結果が C ライブラリの版で変わるので、
  意味論で写す手順が決まらない
- `to_set`（Set は意味論にない）、`%`（ArithmeticSequence。Spinel が CRuby と違う）

## 意味論に入れる場所

- 引数のある `min`・`max` は、`dispatchO` の Range の場合が `rangeNArg` で Range の本体（`rangeMinM`・`rangeMaxM`）に渡す。
  引数のない `min`・`max` は前のまま `evalSend`（`rangeMin`・`rangeMax`）。`dispatch_range` などの補題は「`rangeNArg f vs = false`」を
  前提に足した（既定で `by decide` が埋める）
- ブロックつきの `min`・`max`・`each_entry` は `builtinEnumBlockNames "Range"` の名前と `rangeMoreMethods` の本体
- `harness/ast.rb` の `RANGE_ENUM_METHODS` に `each_entry` を足した（`min`・`max` は前から読める）

## Spinel との差

試した範囲（harness/range_more_check.rb の固定シード 1 と tests/programs/range_minmax_n.rb）で、Spinel が CRuby と違ったのは次の3つ。
下書きは非公開 Artifact「Spinel バグ報告の下書き」に足した。

- Integer の Range の `min`・`max` のブロックが `<=>` の値でないと、Spinel はコンパイルできない（`a - b` は生成した C のコンパイル
  エラー、Float・`break` は拒否）。同じブロックの Array は一致する。回帰は tests/programs/range_minmax_block_spinel_bugs.rb、下書きは
  reports/2026-12-13-range-minmax-block-refused.md（新しい束 T39・A）。差分テストの Spinel と比べる側には、これらの形を入れない
- Array の `min`・`max` のブロックの `break` を Spinel は無視し、最小・最大を返す（エラーなしに違う値）。回帰は
  tests/programs/array_minmax_break_spinel_bugs.rb、下書きは reports/2026-12-13-array-minmax-block-break.md（T16・S）
- break のあるブロックの `each_entry` を引数の位置に直接書き、break しなかったとき、Spinel は受け手ではなく要素の配列を返す
  （変数に入れてから使えば一致する）。回帰は tests/programs/range_each_entry_break_spinel_bugs.rb、下書きは
  reports/2026-12-13-range-each-entry-break-value.md（T16・B）。差分テストの Spinel と比べる側は、変数に入れてから出す

ほかに、`(1..3).max(2**62)` は CRuby が ArgumentError（`rb_ary_new2` の上限）、Spinel が `[3, 2, 1]`、Array の `max` のブロックが
String を返すと CRuby は ArgumentError、Spinel は最大を返す。どちらも書き方がまれなので下書きにしていない（意味論は前者を対象外、
後者を CRuby に合わせる）。

凍結した定理の主張は変えていない。
