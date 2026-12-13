# Hash の Enumerable のメソッドの続きと、Hash が自分で定義するブロックつきのメソッド（2026-12-13）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
docs/coverage/features.md の Hash の「未」「一部」の項目から、評価器の場合分けを変えずに足せるものを選んだ。
範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 足すもの

| メソッド | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| `drop(n)` | 前から n 個の組を除いた組の配列。負の n は ArgumentError | `enum_drop` |
| `one?`・`one? { }`・`one?(pat)` | 条件が真の組がちょうど1つか。2つ目で止める | `enum_one` |
| `grep(pat)`・`grep_v(pat)`（ブロックあり・なし） | `pat === 組` が真（偽）の組。ブロックがあればその値 | `enum_grep0` |
| `min`・`max`（引数・ブロックなし） | 組の配列を `<=>` で比べた最小・最大 | Enumerable#min・max |
| ブロックつきの `each_entry` | 組の配列を1つずつ渡し、自分を返す | `enum_each_entry` |
| ブロックつきの `each_key`・`each_value` | キー（値）を1つずつ渡し、自分を返す | `rb_hash_each_key`・`rb_hash_each_value` |
| ブロックつきの `transform_values`・`transform_keys` | 値（キー）をブロックの値に替えた新しい Hash。`transform_keys` で同じキーになれば後の組の値 | `rb_hash_transform_values`・`rb_hash_transform_keys` |
| ブロックつきの `transform_values!` | 値をブロックの値に置き換えて自分を返す | `rb_hash_transform_values_bang` |
| ブロックつきの `transform_keys!` | 呼んだときの組を順に、新しいキーの表にいまのキーがなければいまのキーを消してから新しいキーに入れる。自分を返す | `rb_hash_transform_keys_bang` |

意味論の対象外にしたもの: ブロックなしの `each_entry`・`each_key`・`each_value`・`transform_*`（Enumerator）、引数の Hash をとる
`transform_keys(h)`・`transform_keys!(h)`、引数かブロックのある `min`・`max`。

## 入れなかったもの

- `tally`・ブロックの値が組の配列になる `group_by`・`sort_by`・`sort`: 組の配列をキーにする Hash と、配列どうしの並べ替えが意味論にない
- `store` の Hash のキー、`compare_by_identity`、`default=`・`default_proc=`（試し書きが CRuby で作れない）
- `count(v)`・`any?(pat)`・`all?(pat)`・`none?(pat)` の組の配列のパターン: Hash の `count` は組み込みの場合で、`any?` などの本体には
  仕様の補題（RangeHashFindLemmas・PredIndexLemmas）がある。本体を変えると証明を直すことになり、並行の段階とぶつかりやすいので見送った

## 意味論に入れる場所

- Hash の本体（`hashMoreMethods`）を `builtinEnumTable` の最後に置く。前にある本体を探す証明の計算は変わらない
- `drop`・`one?`・`grep`・`grep_v`・`each_entry` は、Integer の Range の本体（docs/decisions/2026-12-12-range-methods.md）を
  クラス名で分けた `enumDropM`・`enumOneM`・`enumGrepM`・`enumEachEntryM` で共有する。Range の本体は前と同じ式
- Hash の Enumerable の本体は組の配列を1つずつ受け取る（`Expr.assocEach`）ので、`each_key` などもそれで書く
- `one?(pat)`・`grep(pat)` のパターンが Array か Hash なら `==` で比べる（`hashEqqE`）。Array と Hash は `===` を定義せず
  `Kernel#===`（`rb_equal`）を使うが、意味論の Array#=== はまだない
- `min`・`max` は Enumerable の本体（`enumMinM`・`enumMaxM`）をそのまま使い、名前を `builtinEnumPlainNames "Hash"` に足した
- `harness/ast.rb` の `BUILTIN_ENUM_SENDS` に `each_key`・`each_value`・`transform_values`・`transform_keys`・`transform_values!`・
  `transform_keys!`（`HASH_BLOCK_METHODS`）を足した

## Spinel との差

harness/hash_enum_check.rb の固定シード 1〜4 で、Spinel が CRuby と違ったのは次の3つ（意味論は CRuby に合わせる。回帰は
tests/programs/hash_transform_spinel_bugs.rb、下書きは非公開 Artifact の reports/）。upstream（master）では未確認。

- `transform_keys`・`transform_keys!` でキーの型が変わると、新しいキーが元の型の値として読まれる。Symbol のキーの Hash でブロックが
  Integer を返すと、その数を番号とする Symbol（`{ a: 1 }.transform_keys { 7 }` が `{"": 1}`）になり、Integer のキーの Hash で一部の
  キーだけ Symbol にするとそのキーが Integer になる。エラーなしに違う値（reports/2026-12-13-hash-transform-keys-symbol-id.md、新しい束 T44）
- `transform_keys!` が、新しいキーがまだ読んでいないキーと重なるときに CRuby と違う順に並べる（`{ 3 => :a, 5 => :b, 4 => :c }` で `k - 1`。
  CRuby は 4 を書き換えて前に残す。reports/2026-12-13-hash-transform-keys-bang-order.md、T44）
- `transform_values!` のブロックの `break v` が TypeError（no implicit conversion of Integer into Hash）になる
  （reports/2026-12-13-hash-transform-values-bang-break.md、T16）

ほかに、空の Hash リテラル `{}` の `transform_keys`・`transform_keys!` は C のコンパイルエラー（T6 の既知の型推論）、Symbol と Integer の
比較の ArgumentError のメッセージ（T12 の reports/2026-12-08-symbol-cmperr-says-string.md）を見た。差分テストの Spinel と比べる側は
これらの形を入れず、`--cruby-only` でだけ試す。

凍結した定理の主張は変えていない。
