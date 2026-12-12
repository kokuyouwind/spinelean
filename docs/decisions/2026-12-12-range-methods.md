# Integer の Range のメソッドの続き（2026-12-12）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
docs/coverage/features.md の Range の「未」「一部」の項目から、意味論の根っこ（評価器の場合分け）を大きく変えずに足せるものを選んだ。
範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。対象は両端が Integer の Range（`range`）だけ。

## 足すもの

| メソッド | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| `eql?(v)` | v が Range で、両端と端を含むかが同じなら true。Integer の端は Float・nil の端と `eql?` で等しくならないので、Float の Range・端のない Range とは false | `range_eql` |
| `count(v)` | 要素 `== v` の数。Integer の v は範囲に入れば 1、Integer と等しくならない値（String・Symbol・nil・true・false・Range）は 0 | Enumerable#count（`count_i`） |
| `overlap?(r)` | Integer の Range どうしで、`empty_region_p` の手順どおり。Range でなければ TypeError | `range_overlap` |
| `drop(n)` | 前から n 個を除いた配列。負の n は ArgumentError | `enum_drop` |
| `one?`・`one? { }`・`one?(pat)` | 条件が真の要素がちょうど1つか。2つ目で止める | `enum_one` |
| `grep(pat)`・`grep_v(pat)`（ブロックあり・なし） | `pat === 要素` が真（偽）の要素。ブロックがあれば要素ごとに `===` のすぐあとで呼んでその値を集める | `enum_grep0` |
| `bsearch { }` | 両端が fixnum なら `BSEARCH_FIXNUM`（符号が違うと真ん中を 0 の向きに丸める）、そうでなければ `bsearch_integer_range`。ブロックの値の扱いは Array#bsearch と同じ | `range_bsearch` |
| 幅を省いた `step { }` | 幅 1 | `range_step` |
| `all?(pat)`・`any?(pat)`・`none?(pat)` | `pat === 要素` をブロックの代わりにする。Array・Enumerator・Hash の Enumerable の本体も同じ | `ENUMFUNC` の `*_eqq` |
| `Integer#===` | `==` と同じ（上のパターンが呼ぶ） | `int_equal` |

意味論の対象外にしたもの: `count` の Float の値とオブジェクト、`overlap?` の Float の端・端のない Range、`drop` の Integer でない n と long に
収まらない n、Float・端のない Range のこれらのメソッド（`frange`）。

## 入れなかったもの

- 引数つきの `max(n)`・`min(n)`: 配列を返すのでヒープが要るが、引数なしの `max`・`min` は評価器の純粋な場合（`evalSend`）で、
  それに頼る補題（`EnumBuiltin "Range" "max" false`）がある。引数の数で道を分けるには `dispatchO` の Range の場合を変える必要があり、
  ほかのスレッドとぶつかりやすいので見送った
- ブロックつきの `sort`、`to_set`（Set は意味論にない）、`each_entry`
- 引数1つのブロックに2つの値を渡す `inject { |v| }`・`each_with_index { |v| }` などは、別のスレッドで扱う

## 意味論に入れる場所

- 値を返す `eql?`・`count(v)`・`overlap?` は `evalSendMore` の Range の場合（`rangeEql`・`rangeCountArg`・`rangeOverlap`）
- 配列を作るもの・ブロックをとるものは、Range が自分で定義する本体（`rangeMoreMethods`。`rangeFirstM`・`rangeLastM` と同じく
  `builtinEnumMethods "Range"` の先頭に置く）と、`builtinEnumPlainNames "Range"`・`builtinEnumBlockNames "Range"` の名前
- パターンの引数は `enumPatCallE`: `self.f { |x| pat === x }` と呼び直す（`===` を呼ぶ順は CRuby と同じ）。`enumPredM` の「パターンは対象外」を
  これに置き換えた。レシーバは `self` の入ったローカル変数で書く（`Expr.eachTo` が `self.each` の形を書き換えるので、名前の決まらない
  `f` で止まらないように）。`enumPredM` を開く証明の `simp` に `enumPatCallE` を足した
- 幅を省いた `step` は `blockSendO` の `(a..b).step` の場合に1行足した
- `Integer#===` は `intSendMore` と `builtinMethodNames "Integer"`
- `harness/ast.rb` の `SENDS` に `overlap?`、`BUILTIN_ENUM_SENDS` に `one?`・`grep`・`grep_v`（`RANGE_ENUM_METHODS`）を足した

Hash の `all?(pat)` などは、`[k, v] === 組` の Array#=== が意味論にないので、いまは意味論の対象外のまま（誤った値は出さない）。

## Spinel との差

試した範囲（harness/range_more_check.rb の固定シード 1〜3 と tests/programs/range_methods.rb）で、Spinel が CRuby と違ったのは次の2つ。

- 始まりと終わりの符号が違う Range の `bsearch` で、Spinel は真ん中を負の向きに丸める（CRuby は 0 の向き）。ブロックに渡す値と、
  ブロックが 0 を返す値が複数あるときに返す値が変わる。意味論は CRuby に合わせ、回帰は tests/programs/range_bsearch_mid_spinel_bugs.rb、
  下書きは非公開 Artifact の reports/2026-12-12-range-bsearch-mid-rounding.md（新しい束 T38）。upstream（5345bd0106）でも同じ。
  差分テストの Spinel と比べる側は、bsearch の Range を負の数を含めないものにした
- 幅を省いたブロックつきの `step` で、Spinel はブロックを呼ばずに受け手を返す。回帰は tests/programs/range_step_noarg_spinel_bugs.rb、
  下書きは reports/2026-12-12-range-step-noarg-block.md（T26）。upstream（5345bd0106）では直っている。差分テストは --cruby-only でだけ試す

凍結した定理の主張は変えていない。
