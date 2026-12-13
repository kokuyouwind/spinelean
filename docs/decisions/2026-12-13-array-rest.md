# Array のメソッドの続き（2026-12-13）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
docs/coverage/features.md の Array の「未」「一部」の項目から選んだ。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に
従って決めた。CRuby 4.0.4 の array.c・array.rb・enum.c・range.c と同じ手順を写す。

## 足すもの

| メソッド | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| `===` | `==` と同じ（Array は `===` を定義せず Object#=== を使う）。これで `all?`・`any?`・`none?`・`one?`・`grep` などのパターンに配列を書ける | `rb_equal` |
| `one?`・`one? { }`・`one?(pat)` | 条件が真の要素がちょうど1つか。2つ目で止める。Range と同じ本体（`enumOneM`）。Array は自分の `rb_ary_one_p` を持つが、空なら何も呼ばずに false で、要素を前から毎回いまの長さまで読むので、呼ぶ順は同じ | `rb_ary_one_p` |
| `grep(pat)`・`grep_v(pat)`（ブロックあり・なし） | Range と同じ本体（`enumGrepM`） | `enum_grep0` |
| `each_entry { }` | 要素を順にブロックに渡し、self を返す（`enumEachEntryM`） | `enum_each_entry` |
| `fill(v, start)`・`fill(v, start, len)`・`fill(v, range)` | 始まりは nil なら 0、負なら長さを足して 0 で止める。数は nil なら残り全部、負なら何もしない。Range は `rb_range_component_beg_len`（`err = 1`）で、前にはみ出せば RangeError。終わりが長さより後ろなら nil で伸ばしてから埋める（数が 0 でも伸ばす）。始まりか終わりが `ARY_MAX_SIZE` を越えれば ArgumentError | `rb_ary_fill` |
| `fill { |i| }`・`fill(start) { }`・`fill(start, len) { }`・`fill(range) { }` | 同じ手順で範囲を決めて（`%fill_span`。伸ばしもここ）、位置をブロックに渡して値を書く。ブロックのあとで位置が長さ以上なら止める | `rb_ary_fill` |
| `rfind { }`・`rfind(if_none) { }` | 後ろから要素を渡し、真になった要素。ブロックで配列が縮んだら位置を長さにする。見つからなければ `if_none` が nil でなければその `call` | `rb_ary_rfind` |
| `fetch_values(*idx)`（ブロックなし） | 前から順に `fetch`。範囲の外なら IndexError（`rb_ary_fetch` のメッセージ） | array.rb の `fetch_values` |
| `sort { |a, b| }`・`sort! { |a, b| }` | 下の節 | `rb_ary_sort_bang` |
| `dup` | 中身を写した新しい配列 | `rb_obj_dup` |

## ブロックつきの sort・sort!

CRuby の `sort` はブロックを呼ぶ組と順が libc の `qsort_r` で決まる（docs/decisions/2026-12-08-user-cmp-sort.md）。そこで `%obj_sort` と同じく、
意味論は手順を写さず、自分どうしでないすべての組をブロックで比べた符号の表を作り（`blkCmpTableO`）、表が全前順序（反対称で「以下」が推移的）で、
0（等しい）の組がどれも同じ値のときだけ、その順に並べる（`sortBlockO`）。等しい組が同じ値なら、並べた列は1つに決まるので、
CRuby のどの手順でも同じ列になる。`%obj_sort` と違って、等しい値どうしの 0 は許す（`b <=> a` で同じ数を含む配列を並べる形が多いので）。
次のときは意味論の対象外にする（CRuby では呼ぶ組と順で結果や出力が変わる）。

- ブロックが出力・ヒープ・ローカル変数（呼び出し元の変数を含む）を変えたとき
- ブロックが例外・`break` などで抜けたとき、Integer でない値を返したとき（nil の ArgumentError のメッセージは比べる組で決まる）
- 違う値どうしが 0 になるとき、表が推移的でないとき

`sort!` は長さが 2 以上なら並べた列で置き換え、配列そのものを返す。

`bin/spinelean check`・`run` が止まった場所を探すときの印（harness/locate.rb）は出力を変えるので、`<=>` の本体と同じく、
ブロックつきの `sort`・`sort!` の呼び出しには印を入れない（docs/decisions/2026-12-08-user-cmp-sort.md の「止まった場所の表示」）。

`blockSendO` の場合を足したので、`DenoteProof.lean` の `blockSendO_congr`・`blockSendO_eventually` に `arySortBlockO_congr`・
`arySortBlockO_eventually`（とその下の行・表の補題）を足した。

## 入れなかったもの

- ブロックつきの `fetch_values`（array.rb は `fetch(i, &block)` を呼ぶ。意味論のメソッドは残りの引数を受け取れない）
- `fill` の位置の Float（`NUM2LONG` で切り捨てる）と、Integer・nil・Range でない位置（TypeError）。Integer か nil でない端をもつ Range
- `fill` で長さを 2^24 より大きくするもの（CRuby は確保できれば伸ばす）
- ブロックなしの `rfind`・`each_entry`（Enumerator）
- `sort` のブロックの値が Float などのとき（`rb_cmpint` は `>`・`<` を呼ぶ）

## Spinel との違い

Spinel（固定版）は次の形で CRuby と違う。意味論は CRuby に合わせる。下書きは非公開の Artifact「Spinel バグ報告の下書き」に置いた。

- ブロックつきの `fill` で、位置の nil を TypeError にし、前にはみ出す Range で RangeError にならない（tests/programs/array_fill_block_spinel_bugs.rb、
  reports/2026-12-13-array-fill-block-position.md）
- 数が 0 の `fill`（`fill(v, 3, 0)`・`fill(v, 6..4)`・`fill(3, 0) { }`）で、始まりが長さより後ろでも配列を伸ばさない
  （tests/programs/array_fill_grow_spinel_bugs.rb、reports/2026-12-13-array-fill-empty-grow.md）

ランダムな差分テスト harness/array_rest_check.rb は、Spinel と比べるときはこれらの形を作らず、`--cruby-only` で CRuby とだけ比べる。

## 定理

tests/programs/array_rest.rb を定理の対象に足した（`SpinelSem.Specs.ArrayRest.program_output`。全体の出力の定理）。
凍結した定理の主張は変えていない。
