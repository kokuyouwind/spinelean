# 配列のブロックをとるメソッドの続き（2026-12-12）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の7本目。
配列のブロックなしのメソッドの続き（docs/decisions/2026-12-12-array-methods.md）で入れなかった、ブロックをとる Array のメソッドを足す。
範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 足すもの

どれも CRuby 4.0.4 の array.c の手順を、Enumerable の本体と同じく意味論の式（`aryBlockMethods`）で書く。配列は添字 `%i` で
その都度読むので、ブロックが受け手を書き換えても CRuby と同じところを読む。ブロックなしの呼び出し（CRuby は Enumerator を返す）は意味論の対象外。

| メソッド | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| `map!`・`collect!` | 添字ごとに `self[i] = yield(self[i])`。自分 | `rb_ary_collect_bang` |
| `select!`・`filter!`・`keep_if`・`reject!`・`delete_if` | 残す要素を前に詰める。`break` や例外で抜けても、まだ調べていない要素を詰めて長さを直す（`select_bang_ensure` を `ensure` で写した）。`select!`・`reject!` は何も除かなければ nil | `select_bang_i`・`reject_bang_i` |
| `each_index` | 添字を渡す。自分 | `rb_ary_each_index` |
| `sort_by!` | 長さが2以上なら `sort_by` の結果で置き換える。自分 | `rb_ary_sort_by_bang` |
| ブロックつきの `rindex` | 後ろから渡し、真になった添字。配列が縮んだら添字を新しい長さにする。値の引数があればブロックを使わない | `rb_ary_rindex` |
| ブロックつきの `uniq!` | 長さが1以下なら（ブロックを呼ばずに）nil。ブロックの値で重なりを除き、変わらなければ nil | `rb_ary_uniq_bang` |
| ブロックつきの `min`・`max` | `yield(x, いまの最小)` を `rb_cmpint` で符号にする。nil なら ArgumentError。数の引数は対象外（nil は省略と同じ） | `rb_ary_min`・`rb_ary_max` |
| `bsearch`・`bsearch_index` | 二分探索（0・true・false・nil・Integer・Float の値。ほかの値は TypeError、NaN は ArgumentError） | `rb_ary_bsearch_index` |
| `combination(n)`・`permutation`・`permutation(n)` | 写しの添字の組・並びを辞書順に渡す（`combinate0`・`permute0` をそのまま写した）。n が 0・1 のときはその場の配列を読む | `rb_ary_combination`・`rb_ary_permutation` |

## 意味論に入れる場所

- `Eval.lean` の `aryBlockMethods`（`aryWhileMethods` の隣）を Array の Enumerable の本体の表に足し、名前を
  `builtinEnumBlockNames "Array"` に足した（ブロックつきの呼び出しだけがこの本体を呼ぶ。ブロックなしの `rindex`・`uniq!`・`min`・`max` は
  これまでどおり組み込みの `arraySendO`）。`blockSendO`・`arraySendO` の大きな match には触れていない
- `harness/ast.rb` の `ARRAY_BLOCK_METHODS` を `BUILTIN_ENUM_SENDS` に足した

## 入れなかったもの

ブロックつきの `sort`・`sort!`（比べる順番が CRuby の qsort の実装に依るので、ブロックの副作用が見える）、`cycle`、`repeated_combination`・
`repeated_permutation`、`dig`、Range を引数にとる `[]`、`fill` のブロックつき、`&:sym` で渡す形（`SYM_BLOCK_ONE` に足していない）、
Array 以外（Hash の `select!` など）。`dup` は引き続き意味論の対象外（例では `drop(0)` で写す）。

## Spinel との差

harness/array_block_check.rb（固定シード 1〜3 の 900 個の呼び出し。`break` で抜ける形を含む）では、次のほかは Spinel が CRuby と同じ値と
例外を返した。ブロックの中で受け手を書き換える形（`--cruby-only`）は CRuby と意味論だけを比べ、900 個とも一致した。

- 要素が1つの配列の `sort_by!`・`uniq!` もブロックを呼ぶ（reports/2026-12-12-array-bang-single-yields.md、T22・C）
- `min(nil) { }`・`max(nil) { }`・`permutation(nil) { }` が TypeError、`rindex(x) { }` がブロックを使う、ブロックの値が String の
  `max { }` が ArgumentError にならない（reports/2026-12-12-array-block-arg-checks.md、T12・C）

回帰は tests/programs/spinel_bug_array_bang_single_yields.rb・spinel_bug_array_block_arg_checks.rb。差分テストの既定の比べ方では、
長さ1の配列と nil の引数を作らない。

凍結した定理の主張は変えていない。
