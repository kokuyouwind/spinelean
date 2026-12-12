# 配列のブロックなしのメソッドの続き（2026-12-12）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の6本目。
Hash の続き（docs/decisions/2026-12-12-hash-methods.md）の次に、対応状況の一覧（docs/coverage/features.md）で割合の低い Array（45.9%）の
メソッドを足す。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

選んだのは、ブロックを受け取らず（`blockSendO` と Enumerable の本体 `builtinEnumTable` に触れない）、要素の列の上の関数で書けて、
Spinel が CRuby と同じ結果を返すもの。

## 足すもの

| メソッド | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| `a + b` | つないだ新しい配列 | `rb_ary_plus` |
| `a * n`・`a * str` | `n` 回くり返した新しい配列（負なら ArgumentError、2^30 を越える長さは対象外）・`join(str)` | `rb_ary_times` |
| `&`・`\|`・`difference`・`union`・`intersection`・`intersect?` | `eql?` で比べる集合の演算（要素は Integer・String・Symbol・nil・true・false・NaN でない Float だけ） | `rb_ary_and` ほか |
| `<=>` | 要素を前から `<=>` で比べ、0 でない最初の値。全部 0 なら長さで比べる。配列でなければ nil | `rb_ary_cmp` |
| `eql?` | 長さと要素の `eql?`（要素が Integer・String・Symbol・nil・true・false・Float のときだけ） | `rb_ary_eql` |
| `at`・`fetch(i)`・`fetch(i, d)`・`values_at(i, ...)` | 位置で読む（`fetch` は範囲外で IndexError か既定値） | |
| `a[i, n]`・`slice(i)`・`slice(i, n)`・`drop(n)` | 切り出した新しい配列（`rb_ary_subseq`。範囲外は nil） | |
| `delete_at`・`slice!`・`pop(n)`・`compact`・`compact!`・`clear` | 取り除く | |
| `replace`・`concat(a, ...)`・`push(...)`・`append(...)`・`fill(v)`・`reverse!`・`sort!`・`uniq!` | 書き換えて自分を返す（`uniq!`・`compact!` は変わらなければ nil。`sort!` は Integer だけ、String だけか Symbol だけ） | |
| `flatten`・`flatten(n)`・`flatten!` | 入れ子の配列を開く（再帰する配列は意味論の対象外） | `flatten` |
| `assoc`・`rassoc` | 要素の配列の 0 番目・1 番目を `==` で比べる | |
| `transpose`・`product(a, ...)` | 行と列を入れ替えた・組み合わせた配列の配列（`product` は 2^20 を越える数は対象外） | |
| `rindex(x)`・`one?`・`min(n)`・`max(n)` | 後ろから探す・真の要素がちょうど1つか・小さい（大きい）順の先頭 n 個（Integer だけ、String だけか Symbol だけ） | |
| `to_a`・`to_ary`・`deconstruct` | 自分 | |

整数の引数（位置・個数）が long に収まらないもの（CRuby は RangeError）は意味論の対象外にした。

## 意味論に入れる場所

- `Eval.lean` に `arraySendRest` を足し、`arraySendMore` の最後の場合から渡す（`arraySendO` の場合を増やすと、配列のメソッドを開く
  証明が重くなる。`arraySendMore` はモードと番地を受け取るようにした）
- `+` と `*` は二項演算（`binopO`）なので、左辺が配列のときだけ `arrPlusO`・`arrTimesO`・`arrTimesStrO` に渡す。
  これで「右辺が Integer・文字列なら `evalBinOp`」という補題 `binop_r_int`・`binop_r_str` が `*` で成り立たなくなったので、
  前提 `NoArrMul op a`（`op` が `*` でないか、`a` が配列でない）を足した。具体的な演算子か左辺からインスタンスで決まるので、
  simp で使う箇所は変えなくてよい。`binop_ref_nonref` にも同じ前提（既定は `by simp`）を足した
- `harness/ast.rb` の `SENDS` に新しい名前を足した（`dig` はまだ足さない。docs/decisions/2026-12-12-hash-methods.md）

## 入れなかったもの

ブロックをとるもの（`map!`・`select!`・`reject!`・`delete_if`・`keep_if`・`each_index`・`bsearch`・`sort!` のブロックつき・`combination`・
`permutation` など）、パターンを引数にとる `any?`・`all?`・`none?`・`one?`、Range を引数にとる `[]`・`slice`・`values_at`・`fill`、
`fill(v, start, len)`、`dig`、`pack`、`cycle`、`sum` 以外の数の集計。

## Spinel との差

試した範囲（harness/array_more_check.rb の固定シード 1〜3 の 900 個の呼び出しと tests/programs/array_pages.rb）では、Spinel は CRuby と
同じ値と例外を返した。

配列の `+` が意味論に入ったので、harness/sym_block_check.rb の `{ a: 1, b: 2 }.inject(&:+)` に意味論が答えを出すようになり、
Spinel がこの形を NoMethodError にすることが見えた（ブロック `{ |x, y| x + y }` なら動く）。下書き
reports/2026-12-12-hash-inject-symbol-block.md と回帰 tests/programs/spinel_bug_hash_inject_symbol.rb を足し、sym-block-check の
SPINEL_SKIP にこの形を足した。

凍結した定理の主張は変えていない。
