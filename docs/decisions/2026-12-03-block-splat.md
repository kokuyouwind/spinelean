# 段階48: 配列を分解して受け取るブロック・chunk_while・slice_when・String の配列の min・max（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階47 の「次の候補」から、
組み込みの `each`・`map` などに `|a, b|` のブロックを渡して配列を分ける形、`chunk_while`・`slice_when`、String の配列の `min`・`max`・`minmax` を入れる。
`sort` も同じ比べ方で済むので一緒に入れた。

手順は CRuby のブロックの引数の束ね方（Proc と同じ）、enum.c の `slicewhen_ii`・`slicewhen_i`、array.c の `ary_min_opt_string`・`ary_max_opt_string` に合わせ
（このスレッドではソースを取り寄せず、知っている手順を CRuby 4.0.4 の実行で確かめた。ブロックの副作用の順を含む）、CRuby と Spinel（固定したタグ）で
出力が一致することを先に確かめた（`tests/programs/block_splat.rb`）。食い違った形は Spinel のバグとして reports/ に下書きした（下記）。

## 入れたもの

- `Eval.lean`:
  - `blockO`: 引数が2つ以上（か 0 個）のブロックは、`yield` で呼ばれるブロック（段階5 の `yieldBlkO`）と同じく、配列を1つだけ渡されたら要素に分解し
    （`yieldArgs`）、足りない引数は nil、多い値は捨てる。今までの場合（引数1つ以下に値1つ以下、引数2つに値2つ）はそのまま先に見るので、
    既存の補題と `Specs/*.lean` の証明は変えていない
  - `chunk_while`・`slice_when`（`enumSliceWhenE`・`enumSliceWhenMethods`）: CRuby の `slicewhen_ii` と同じ手順の本体を、内部の名前
    `%chunk_while`・`%slice_when` で、include Enumerable したクラスと組み込みの Array・Range・Hash（`builtinEnumMethods`）に写す。ブロックには
    前の要素といまの要素の2つを渡す（Hash は組の配列 `[k, v]` を2つ）
  - `arraySendO` の `min`・`max`・`sort`: 要素がどれも String なら辞書順（`charsCmp`。意味論の文字列は ASCII だけなので `rb_str_cmp` のバイト順と同じ）。
    `minmax` は段階47 から `[self.min, self.max]` なので、これで String の配列も使える
- `harness/ast.rb`: `x.chunk_while { |a, b| ... }.to_a`・`x.slice_when { ... }.to_a` を `x.%chunk_while { ... }`・`x.%slice_when { ... }` に読み替える
  （信頼する基盤）。ブロックの直下の `break`・`return` は読まない
- `harness/balas_hints.rb`: `.to_a` のない `chunk_while`・`slice_when` と、そのブロックの `break` の案
- 定理（`BlockSplatLemmas.lean`）: `blockO_splat`・`blockO_splat_eq`、辞書順の性質（`charsCmp_swap`・`charsCmp_trans`）、
  `strsMin_spec`・`strsMax_spec`・`strSort_perm`・`strSort_sorted` と、配列のメソッドを状態に当てた形（`arr_min_strs_run` など）
- 定理の対象: `tests/programs/run_ranges.rb`（`Specs/RunRanges.lean`。全体の出力の定理）

## 決めたこと

- **`chunk_while`・`slice_when` は、すぐに `.to_a` をつけた形だけを読む**。CRuby はこれらで Enumerator を返し、回すたびにブロックを呼ぶ。
  意味論には Enumerator がない。`.to_a` はすぐに全部を回すので、ブロックを呼ぶ順と回数は CRuby と同じになる。`.each { }`・`.map { }` を直接
  つなぐ形は、外のブロックと中のブロックの呼び出しが交互になるので、まだ読まない（`.to_a.map { }` と書けば読める）
- **`chunk_while`・`slice_when` のブロックの `break` は読まない**。CRuby ではブロックが Proc になって Enumerator から呼ばれるので
  LocalJumpError（break from proc-closure）になり、Spinel はコンパイルを断る。`return` も Proc の return の行き先が絡むので読まない。`next v` は読む
- **引数が1つのブロックに値を2つ以上渡す形は、今までどおり意味論の対象外**。Hash の `each { |pair| ... }` は CRuby では組の配列を1つ渡す
  （`each_pair_i`）ので、値を1つ目の引数にだけ束ねると食い違う。引数のないブロックは値を捨てるだけなので扱う
- 配列への分解は Array だけ。CRuby は `to_ary` を持つオブジェクトも分解するが、BalasRuby のクラスは `to_ary` を定義できない（段階45 の `flat_map` と同じ）
- String の配列の `min`・`max` は、CRuby と同じく「前の結果より真に小さい（大きい）ときだけ入れ替える」。同じ文字列は値として区別できないので結果に影響しない。
  Integer と String がまざった配列（CRuby は `<=>` が nil で ArgumentError）と Float の配列は、今までどおり意味論の対象外

## Spinel との差（reports/ に下書き。提出はしていない）

- `reports/2026-12-03-chunk-while-next-value.md`（束 T17）: `chunk_while`・`slice_when` のブロックの、条件つきの `next v` の値が使われない
  （`tests/programs/spinel_bug_chunk_while_next.rb`）。条件をつけない `next v` と三項演算子は CRuby と同じ
- `reports/2026-12-03-slice-when-one-param.md`（束 T17）: 引数1つのブロックの `slice_when`・`chunk_while` が実行時に NoMethodError
  （`tests/programs/spinel_bug_slice_when_one_param.rb`）

## 次の候補

`chunk_while`・`slice_when` の一般の仕様（区切りを並べると元の並び、区切りの中は隣どうしがブロックを満たす。本体が配列を作るので `EachYields` の
ヒープを変えない前提が使えず、前提の形から考える）、Enumerator（`each_slice(2).to_a`・`each_with_index.map` など）、`chunk`、
Integer と Float がまざった配列の `min`・`max`、`*` の多重代入・`A::B`、`format`、`print`。
