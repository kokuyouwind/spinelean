# 組み込みのクラスの Enumerable の残り（2026-12-14）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
docs/decisions/2026-12-13-struct-enumerable.md で `include Enumerable` したクラスと Struct に足した `compact`・`drop`・`each_entry`・`one?` を、
組み込みのクラスにも広げる。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## いまの状態

Array・Range・Hash は、それぞれの表（`aryRestMethods`・`rangeMoreMethods`・`hashMoreMethods`）で `one?`・`grep`・`grep_v`・`each_entry`
などをすでに持つ（Array・Hash の `compact` は自分のメソッド）。残っていたのは Enumerator で、`compact`・`drop`・`grep`・`grep_v`・`one?`・
`each_entry` がどれも「メソッドがない」で意味論の対象外だった。もう1つ、Enumerable の本体のブロックつきの `sort` が、どのクラスでも
意味論の対象外だった（Array は自分の `sort` を使うので動く）。

## 足すもの

| 対象 | メソッド | 本体 |
| --- | --- | --- |
| Enumerator | `compact`・`drop`・`grep`・`grep_v`・ブロックつきの `each_entry` | Range・Hash と同じ本体（`enumCompactM`・`enumDropM`・`enumGrepM`・`enumEachEntryM`）の `each` を `%each_pack` にしたもの（`enumrMoreMethods`） |
| Enumerator | `one?` | 次の節 |
| Enumerable の本体（Enumerator・Range・Hash・Struct・`include Enumerable` したクラス） | ブロックつきの `sort` | `enum_sort` と同じく、要素を集めた新しい配列をブロックつきの Array#sort で並べる（`enumSortBlkE`） |

Range・Hash のブロックつきの `sort` は、組み込みのメソッドから Enumerable の本体に渡す名前（`builtinEnumBlockNames`）に `sort` を足した。
Hash のブロックなしの `sort` は、組の配列（`[[:a, 1], ...]`）の並べ替えが Array#sort の対象外なので、そのまま意味論の対象外。

### 値を2つ渡す Enumerator（`each_with_index` など）

CRuby 4.0.4 の enum.c で、`compact`（`compact_i`）・`drop`（`drop_i`）・`grep`（`grep_i`・`grep_iter_i`）・`each_entry`（`each_val_i`）は
`ENUM_WANT_SVALUE` で値を配列1つにまとめてから使う。`%each_pack` がまとめた値を渡すので、本体はそのままでよい。

`one?` だけは、ブロックがあるとき `enum_yield` で値を分けてブロックに渡し、ブロックがないときとパターンの引数のときはまとめた値を使う。
そこで Enumerator の `one?` は `enumrValsE`（`map`・`count` などと同じ、覚えたメソッドで分ける本体）で包む。
Range・Hash の `one?(pat)` は自分を `{ |x| pat === x }` つきで呼び直すが、Enumerator で呼び直すとブロックが分けた値の1つ目だけを
受けてしまう。Enumerator の `one?` は呼び直さず、1つの繰り返しの中で「パターンがあれば `pat === まとめた値`、なければブロックか要素」を
条件にする。

パターンの `===` は Hash と同じ `hashEqqE`（Array と Hash のパターンは `Kernel#===` なので `==`、ほかは `===` を呼ぶ）。

## 入れなかったもの

- `xs.map(&h)`（Hash を `&` で渡す）: 意味論は、組み込みのメソッドに `&` で Proc を渡す呼び出し（`xs.map(&pr)`）をまだ扱わない
  （`procDispatchO` が Array・Hash・Proc の受け手と、オブジェクトでない受け手を対象外にする）。Proc を組み込みのメソッドのブロックとして
  呼ぶには、評価器の `sendProc` の規則に Proc をブロックにする場合を足すことになり、lambda の引数の数の検査（`rb_yield_force_blockarg` で
  配列を分ける `map` などと、分けないメソッドがある）と、`break` の行き先も合わせる必要がある。`harness/ast.rb` で
  `xs.map { |x| pr.call(x) }` に読み替える案は、lambda の引数が2つのときや値を2つ渡すメソッドで CRuby と食い違うので採らない。別の作業にする
- Enumerator・Hash の `min(n)`・`max(n)`（`rb_nmin_run`。`<=>` を呼ぶ順が並べ替えと違う）
- Hash の `group_by`・`tally`・`uniq { }`・`sort_by`（キーが組の配列になり、Hash のキーと `sort_by` のキーが意味論の対象外）
