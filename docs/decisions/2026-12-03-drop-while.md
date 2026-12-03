# 段階68: `take_while`・`drop_while`（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階67 の「次の候補」から `drop_while` を選び、
調べたところ組み込みの Array の `take_while` もまだ意味論の対象外だった（段階46 で、ブロックが配列を書き換えると Enumerable の本体と
結果が違うので外していた）ので、あわせて入れた。凍結した主張は変えていない。

## 意味論（`Eval.lean`・`harness/ast.rb`）

- **Enumerable の `drop_while`**（`enumDropWhileBody`。CRuby 4.0.4 の enum.c の `drop_while_i`）: 印 `%f` が立つまではブロックを呼び、
  値が truthy でなければ印を立てる。印が立っていれば要素を集める（印が立ったあとはブロックを呼ばない）。`enumerableMethods` に足したので、
  `include Enumerable` したクラス・組み込みの Range と Hash（Hash は組の配列 `[k, v]` を渡す）・Enumerator（`each` を `%each_pack` にしたもの）で
  使える。ブロックなしの呼び出し（CRuby は Enumerator を返す）は意味論の対象外
- **組み込みの Array の `take_while`・`drop_while`**（`aryWhileBody`。array.c の `rb_ary_take_while`・`rb_ary_drop_while`）: 先頭から順に
  ブロックを呼び、値が truthy でない最初の添字 `%i` で `break` して止め、**最後に**いまの配列から切り出す（内部のメソッド `%take`・`%drop`。
  `rb_ary_subseq` と同じく、配列が縮んでいれば短く切る）。Enumerable の本体と違い、ブロックが配列を書き換えると結果に映る
  （`b.take_while { |x| b[0] = 9; x < 5 }` は `[9, 4]`）。`builtinEnumMethods "Array"` の先頭に置くので、Enumerable の本体の `take_while` より先に見つかる
- `harness/ast.rb` の `ENUMERABLE_METHODS` に `drop_while` を足した（`include Enumerable` したクラスで呼べる名前）

`%i` を1ずつ足すので、Spinel のモードでは要素の数が `2^63 - 1` より小さいことを定理の前提にする（段階58 の `find_index` と同じ）。

## 証明（`DropWhileLemmas.lean`）

- `arr_while_call`: Array の `take_while`・`drop_while` の共通の形。ブロックが状態を変えずに `q x` を返すなら、繰り返しは `%i` を
  `(xs.takeWhile p).length` にして止まる（`each_arr_stops` に、止まったところの不変条件を渡す）
- `arr_take_while_call`・`arr_drop_while_call`: 結果は `xs.takeWhile p`・`xs.dropWhile p`（`p x = (q x).truthy`）の新しい配列
- `enumr_drop_while_yieldsW`: **Enumerator の `drop_while` の一般の仕様**。`%each_pack` が結果の配列を書き換えてよい形で値を順に渡すなら
  （段階63 の `ChunkYieldsW`）、不変条件 `J i d vs`（`d` は印）を、印が立っていなければブロックの値で、立っていればブロックを呼ばずに進める
- `enumr_drop_while_sel`: ブロックの値が渡す値ごとに決まる（`sel rs[i]`）場合。結果の中身と要素の列の対応 `P` を渡すと、結果は
  `rs.dropWhile sel` を表す
- `enumr_arr_drop_while`・`enumr_range_drop_while`・`enumr_chunk_drop_while`・`enumr_slice_drop_while_v`: 配列・Range の `each`、
  `chunk`・`chunk_while`・`slice_when` の Enumerator の場合（区切りの列は `RunsAtF`・`SliceAtF`）

## 例（`tests/programs/drop_while.rb`、`Specs/DropWhile.lean`）

- `over_prefix`・`after_over`: `xs.take_while { |x| x > t }`・`xs.drop_while { |x| x > t }` は `ns.takeWhile (· > t)`・`ns.dropWhile (· > t)`
- `from_non_positive`: `xs.each.drop_while { |x| x > 0 }` は `xs.dropWhile (0 < ·)`
- `runs_from_short`: `xs.slice_when { |a, b| b <= a }.drop_while { |r| r.size >= 2 }` は、増えていく区切り（`ascRuns`）の先頭から続く
  長さ2以上の区切りを捨てた残り
- 全体の出力（Range・Hash・`chunk`・`include Enumerable` したクラスの `drop_while`、nil・Symbol を返すブロックを含む）は `program_output`

`drop_while.rb` は CRuby・Spinel・意味論で一致する。ブロックが配列を書き換える形は Spinel だけ違う（渡した要素を集める）ので、
`reports/2026-12-03-array-take-while-live.md`（束 T10）に下書きし、回帰 `tests/programs/spinel_bug_array_take_while_live.rb` を置いた。

## 対象外にしたもの・次の候補

- `chunk`・`chunk_while`・`slice_when` の Enumerator の `take_while`（中心の繰り返しを止まる形 `PackStopsW` で示し直す）
- ブロックが配列を書き換える形の Array の `take_while`・`drop_while` の仕様（今回の補題はブロックが状態を変えない形）
- 組み込みの Range・Hash の `take_while`・`drop_while` の一般の仕様、ブロックなしの `drop_while`（Enumerator）
