# Hash のブロックなしのメソッドの続きと nil・true・false の演算（2026-12-12）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の5本目。
Integer・Float・String と Symbol に続いて、対応状況の一覧（docs/coverage/features.md）で割合の低い Hash（27.5%）と、
NilClass（12.5%）・TrueClass（33.3%）のメソッドを足す。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

選んだのは、ブロックを受け取らず（`blockSendO` と、並行して進む `each_with_object` の段階に触れない）、組の列の上の関数で書けて、
Spinel が CRuby と同じ結果を返すもの。

## 足すもの（Hash）

| メソッド | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| `to_h`・`to_hash`・`deconstruct_keys(k)` | 自分 | `rb_hash_to_h` ほか |
| `compare_by_identity?`・`default`・`default(k)`・`default_proc` | false・既定値・既定値・nil（`Hash.new` のブロックは意味論にない） | |
| `store(k, v)` | `h[k] = v` と同じ | |
| `dig(k)` | `h[k]`（既定値を使う）。キーを2つ以上渡すものは入れていない。意味論にはあるが、`harness/ast.rb` はまだ読まない（下） | `rb_hash_dig` |
| `assoc(k)` | `[k, v]` か nil。キーを `==` で比べるので、Float のキーか引数は意味論の対象外 | `rb_hash_assoc` |
| `values_at(k, ...)`・`fetch_values(k, ...)` | 値（なければ既定値）の配列・なければ KeyError | |
| `slice(k, ...)`・`except(k, ...)` | 引数のキーの組だけ・除いた新しい Hash（既定値は nil） | |
| `invert` | 値をキーにした新しい Hash（値が Hash のキーにできないものなら意味論の対象外） | |
| `compact`・`compact!` | 値が nil の組を除く（`compact` は既定値を残す。`compact!` は除いたものがなければ nil） | |
| `clear`・`rehash`・`shift` | 空にする・自分・最初の組を取り除いて `[k, v]`（空なら nil） | |
| `flatten`・`flatten(1)` | キーと値を交互に並べた配列 | |
| `merge(h, ...)`・`merge!`・`update`・`replace(h)` | 引数の Hash の組を順に足す（あるキーは値だけ置き換え）・組と既定値を写す | `rb_hash_update` ほか |
| `transform_keys(map)` | キーを `map` で置き換えた新しい Hash（`map` にないキーはそのまま） | |
| `has_value?`・`value?`・`key(v)`・`rassoc(v)` | 値を `==` で探す | `rb_equal(value, v)` |
| `<=`・`<`・`>=`・`>` | 部分集合（値は `==` で比べる） | `hash_le` |
| `eql?` | 組ごとに、値を `eql?` で比べる（1 と 1.0 は違う）。Hash でなければ false | `hash_equal(h1, h2, TRUE)` |

Array・Hash をキーにして探すとき（`h[[1, 2]]`・`h.key?({ c: 3 })`・`fetch`・`delete`・`values_at` など）は、表のキーがどれも
Integer・String・Symbol・nil・true・false・Float なら、等しいキーはないと決めた（`hashMissKey`）。`Array#eql?`・`Hash#eql?` は
Array・Hash でない値には false で、`hash` と `eql?` はユーザーのクラスに定義できない（`reservedMethodNames`）ので、探す途中で
ユーザーのメソッドも呼ばれない。Array・Hash のキーを足す（`h[[1]] = 2`）のは、これまでどおり意味論の対象外。

## 足すもの（nil・true・false）

`&`・`|`・`^`（右辺の真偽で決める）、`===`（同じ値か。CRuby の `rb_equal`）、nil の `to_i`（0）・`to_f`（0.0）。
nil の `to_a`・`to_h` はヒープに置くものを作るので入れていない。

## 意味論に入れる場所

- `Eval.lean` に `hashSendMore` を足し、`hashSendCore` の場合のどれにも当たらない呼び出しを渡す（`hashSendCore` の場合を増やすと、
  Hash のメソッドを開く証明が重くなる）。渡すとき、1つ目の引数の書き換えできる String は中身の String にする
  （`hashSendO_ref_key` が成り立つように。2つ目以降のキーは `hashSendMore` が読む）
- キーが Array・Hash の呼び出しは、`hashRefKeyO`（受けつけないキーのときの道）から `hashMissO` に渡す
- 値の `==` は CRuby モードの `eqH`（`hashValEq`）で比べる。`hashSendO` はモードを受け取らないが、`==` はモードによらない
  （`eqH_mode`。HashMoreLemmas.lean）。`hashSendO` にモードを足すと、171 か所の `dispatch_hash` と Hash の補題を直すことになるので避けた
- 書き換えるもの（`store` を除く）は、`each` の間（`n ≠ 0`）なら意味論の対象外にした（CRuby は一部を許すが、意味論は位置で数えているため）
- nil・true・false は `evalSendMore` に `nilSendMore`・`boolSendMore` を足し、名前の表 `nilBoolQueryNames` にない名前はこれまでどおり
  `evalUnary` に渡す
- `harness/ast.rb` の `SENDS` に Hash の新しい名前を足した。ただし `dig` は足していない（意味論の `hashSendMore` にはある）。
  `Array#dig` は要素に `dig` を暗黙に呼ぶので、`SENDS` に足すと `tables-check` が `dig` をトップレベルに定義させない名前
  （`TOP_RESERVED`・意味論の `topReservedNames`）に入れるよう求める。名前の表を変えるのは別の作業にする（`flatten`・`compact`・`dig` などは Array も同じ名前を持つが、
  Array の値では意味論の対象外のまま）

## 入れなかったもの

ブロックをとるもの（`select`・`reject`・`map`・`each_key`・`transform_values`・`delete_if` など）、Enumerable のもの（`min`・`sort`・
`tally`・`one?`・`drop`・`grep` など。`builtinEnumTable` に足す別の作業）、パターンを引数にとる `any?`・`all?`・`count`、
`transform_keys!`、`flatten(2)` 以上、キーを2つ以上の `dig`、`compare_by_identity`、`to_proc`。

## Spinel との差

試した範囲（harness/hash_more_check.rb の 300 個の呼び出しと tests/programs/hash_settings.rb）では、Spinel は CRuby と同じ値と例外を返した。

凍結した定理の主張は変えていない。
