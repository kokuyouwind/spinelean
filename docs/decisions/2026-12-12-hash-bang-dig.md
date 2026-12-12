# Hash の select! などと Integer#[] の Range（2026-12-12）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の8本目。
直前の Array のブロックをとるメソッド（docs/decisions/2026-12-12-array-block-methods.md）で入れなかったもののうち、Hash の破壊的なメソッドと
Range を引数にとる Integer#[] を足す。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 足すもの

### Hash の select!・filter!・keep_if・reject!・delete_if

CRuby 4.0.4 の hash.c の `rb_hash_select_bang`・`rb_hash_keep_if`・`rb_hash_reject_bang`・`rb_hash_delete_if` は、Hash 自身を
`rb_hash_foreach` で回し、`keep_if_i`・`delete_if_i` がブロックにキーと値の2つ（`rb_yield_values(2, ...)`）を渡して、消す組はその場で
`ST_DELETE` で消す。だから次のことが起きる。

- 後の回のブロックからは、それまでに消した組が消えて見える（`h.size` が減っていく）
- `break` や例外で抜けても、それまでに消した組は消えたまま
- 回している間は `each` と同じで、新しいキーを足すと RuntimeError

意味論の `hashKeepBangO`（`blockSendO` の Hash の場合）は、`each` と同じ `hashIterO`（`each` の数を増やし、抜けたら戻す）で回し、
`i` 回目には「始めたときの組の数 − いまの組の数」（それまでに消した数）を `i` から引いた位置の組を渡す。回している間はブロックが組を
足せず（RuntimeError）、消せない（`delete` などは `each` の間は意味論の対象外）ので、組を消すのはこの繰り返しだけで、位置はずれない。
ブロックの値の真偽が残す側と違えば、その位置の組をすぐに消す。

| メソッド | 値 |
| --- | --- |
| `select!`・`filter!` | 偽の組を消す。1つも消さなければ nil、消せば自分（空の Hash はブロックを呼ばずに nil） |
| `keep_if` | 偽の組を消す。自分 |
| `reject!` | 真の組を消す。1つも消さなければ nil、消せば自分 |
| `delete_if` | 真の組を消す。自分 |

ほかの `each` の途中で（同じ Hash に）呼ぶもの（CRuby は組を消せる）は意味論の対象外。引数1つのブロック（`|pair|`）は、
`select` と同じく意味論の対象外のまま（CRuby はキーだけを渡すが、Hash の `each`・`map` は組の配列を渡すので、意味論の `blockO` は
引数1つのブロックに2つの値を渡す形をまとめて対象外にしている）。

### Integer#[] の2引数と Range

CRuby 4.0.4 の numeric.c の `int_aref2`・`int_aref1` を写した（`intAref2`・`intArefRange`）。

| 形 | 値 |
| --- | --- |
| `n[b, l]` | `(n >> b) & ((1 << l) - 1)`。`l` が負なら `1 << l` は 0 なので `n >> b` |
| `n[b..e]`・`n[b...e]` | `b < e` なら `n[b, 幅]`、`b = e` なら端を含めば `n[b]`（含まなければ 0）、`b > e` なら `n >> b` |
| `n[b..]` | `n >> b` |
| `n[..e]`・`n[...e]` | `e` が負なら 0。ほかは取り出す桁（`e` まで、または `e` の手前まで）がどれも 0 なら 0、ほかは ArgumentError |

Spinel モードで結果が int64 に収まらないものは意味論の対象外（Spinel は C の整数のまま計算して桁を落とす。収まるものは
固定シードの総当たりで CRuby と同じだった）。端が Float の Range は意味論の対象外。

## 入れなかったもの

- キーを2つ以上の `dig`（Array・Hash）: `harness/ast.rb` が `dig` を読むと、`tables-check` が `dig` をトップレベルに定義させない名前に
  入れるよう求める（`Array#dig` は途中の値に `dig` を暗黙に呼ぶ）。その表（意味論の `topReservedNames`）は凍結した定理の前提
  （DSL の WF の `topNameOk`）に入っているので、名前を足すのはユーザーの承認を待つ
- ブロックつきの `sort`・`sort!`（比べる順番が CRuby の qsort の実装に依る）
- 引数1つのブロックを Hash の `select` などに渡す形（上）

## Spinel との差

harness/hash_bang_check.rb（`make hash-bang-check`）で比べた。始まりのない Range の Integer#[] を、Spinel は取り出す桁がどれも 0 でも
ArgumentError にする（reports/2026-12-12-int-aref-beginless-range.md。回帰は tests/programs/spinel_bug_int_aref_beginless.rb）。
差分テストの既定の比べ方では、始まりのない Range と int64 を越える結果を作らない（`--cruby-only` で CRuby と意味論だけを比べる）。

凍結した定理の主張は変えていない。
