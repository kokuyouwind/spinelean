# 値を2つ渡す Enumerator の lazy、Lazy の残りの段と eager、Enumerator の残り（2026-12-15）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続きで、
2026-12-15-enumerator-lazy.md で入れなかったものと、docs/coverage/features.md の Enumerator の未・一部の項目から選んだ。範囲は
ユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。意味論の根っこ（`eval`・`Value`・`HeapObj`）は変えず、
Enumerable の本体と Enumerator・内部の配列のメソッドの表だけを足した。

## 値を2つ渡す Enumerator の lazy

CRuby 4.0.4 の Lazy は、`each_with_index` などの値2つを配列1つにまとめて段のあいだを渡す。段の Proc への渡し方は段ごとに違う
（実測。enumerator.c の `lazyenum_yield` と `lazyenum_yield_values`）:

| 段 | Proc への渡し方 | 次へ渡す値 |
| --- | --- | --- |
| `map`・`filter_map`・`flat_map` | 2つに分けて渡す（`{ |v| }` の v は1つ目） | 1つ（Proc の値） |
| `take_while`・`drop_while` | 2つに分けて渡す | 前と同じ（2つ） |
| `select`・`reject`・`uniq`・`grep` のブロック | まとめた配列1つ | 前と同じ（`grep` のブロックつきは1つ） |
| `take`・`drop`・`compact`・ブロックなしの `uniq`・`grep`・`grep_v` | — | 前と同じ |
| Proc つきの `with_index` | （値, 番号）の2つ。値はまとめた配列のまま | 1つ（値） |
| Proc のない `with_index`・`each_with_index` | — | 2つ（`[値, 番号]`） |

その場で回すメソッド（`count { |v| }`・`min_by` など）には、最後の段が2つなら2つで渡す（2つの値の Enumerator と同じ）。

意味論は、段の Enumerator が値を2つ渡すかを段を作るとき（`%lazy_e`）に決め、2つなら `%lazy_y2`（`enumrKinds` の3つ目が true）を
覚えた Enumerator を作る。本体は `%lazy_y` と同じで（`lazyYE two`）、前の段が2つなら `%each_pack` でまとめて受け、2つに分けて渡す段は
`call(x[0], x[1])`、次へ渡すときは `two` なら2つに分けて `yield` する。2つの値の Enumerator の扱い（`enumrTwoE`・`enumrValsE`・
`enumrSymOkE`）に `%lazy_y2` を足した。

`&:sym` の段は `harness/ast.rb` が lambda の Proc にする。2つに分けて渡す段で CRuby は `5.sym(0)` の ArgumentError にするが、
メッセージが違うので、意味論は lambda の Proc を2つに分けて呼ぶ形を対象外にする（1つで渡す段は CRuby と同じ）。

## Lazy の段と eager

- `with_index(offset)`・`each_with_index`（ブロックは省ける）。offset は nil（0）か Integer だけ（CRuby は Float も受けて番号を Float で
  始める。String は TypeError）。ほかは対象外
- `uniq`（ブロックは省ける）、`grep(pat)`・`grep_v(pat)`（ブロックは省ける）
- `eager`: 段の Enumerator を `%each_pack` で回すふつうの Enumerator（`%lazy_eager`）。CRuby の `eager` の Enumerator は値を
  まとめた配列1つで渡す（実測: `x.lazy.select { true }.eager.map { |v| v }` は `[[5, 0], ...]`）。変数に入れて何をつないでもよい。
  `size` は対象外（CRuby は段ごとに大きさを求める。意味論の段の Enumerator も対象外にした）

段は `[前の段, :with_index, [offset, Proc か nil]]`・`[前の段, :uniq, Proc か nil]`・`[前の段, :grep, [pat, Proc か nil]]`。

## Enumerator の残り

- `next_values`・`peek_values`: 2つの値の Enumerator なら `next`（`peek`）の配列の写し、ほかは `[値]`
- `with_object(memo)`: ブロックに（値か まとめた配列, memo）を渡して memo を返す。ブロックなしは `each_with_object(memo)` と同じ Enumerator
- `cycle(n)`: Range と同じ `enumCycleE` を Enumerator の表に（2つの値はまとめた配列で回す。`enum_cycle` の `ENUM_WANT_SVALUE`）
- ブロックつきの `min`・`max`（Enumerable の本体。Struct・include Enumerable のクラスも）: `min_ii`・`max_ii` の順に `yield(要素, いまの値)`。
  n つきは Set と同じく、要素を集めてブロックの `sort` で並べた先頭 n 個（`enumMinMaxBlkE`。Set の `setMinMaxBlkE` もこれを使う）

## 入れなかったもの

- キーが等しい要素のある `min_by(n)`・`max_by(n)`: CRuby の `rb_nmin_run` は `ruby_qsort`（glibc の `qsort_r`）で並べるので、等しい
  キーの並びがプラットフォームの qsort の実装で変わる。意味論で1つに決められない
- `feed`、`Enumerator.new`、`Lazy#zip`・`each_slice`・`chunk_while`・`slice_when`・`next`・`size`・`inspect`、Lazy を変数に入れる形
- `sort { |v| v }` のような、比べる関係にならないブロックの `sort`（Array と同じく対象外）

## Spinel との差（固定版）

- 2つの値の Enumerator の lazy で、`map { |v| }`・`count { |v| }` などにまとめた配列のまま渡す、`drop_while { |v, i| }` の i が nil、
  `map.with_object` が NoMethodError（下書き reports/2026-12-15-lazy-two-values.md。tests/programs/enumerator_lazy_two_spinel_bugs.rb）
- Lazy の `grep`・`grep_v`・`eager`、2つの値の Lazy の `compact`・`uniq`・Proc つきの `with_index`、2つの値の Enumerator の `cycle` を
  コンパイルで断る（tests/programs/enumerator_lazy_more.rb）
