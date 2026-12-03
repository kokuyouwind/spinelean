# 段階72: キーが Symbol・nil の `chunk` の Enumerator の `partition`・`drop_while`・`take_while`（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階70・71 の「次の候補」から、
`chunk` の Enumerator の `partition`・`drop_while`・`take_while` を、キーに Symbol と特別な値（nil・`:_separator`・`:_alone`。
段階70 の `ChunkKey`）を許す形に広げることを選んだ。意味論（`Eval.lean`）・`harness/ast.rb`・凍結した主張は変えていない。
段階66・68・69 の `PlainKey` の形の定理も消さずに残した（主張は変えていない）。

## 一般の仕様（`ChunkKeyWhileLemmas.lean`）

- `partition`: `enumr_chunk_packPK`（段階70 の `enumr_chunk_pack_yieldsK` を、結果の2つの配列を書き換えてよい形 `PartW` にしたもの）から
  `enumr_chunk_partitionK`（段階66 の一般の仕様 `enumr_partition_yieldsW` を当てたもの）と、区切りごとにブロックの値が決まる場合の
  `enumr_chunk_partition_selK`（結果を区切りの `filter sel`・`filter (!sel)` で読む形）
- `drop_while`: 段階70 の `enumr_chunk_packK` に段階68 の `enumr_drop_while_sel` を当てた `enumr_chunk_drop_whileK`
- `take_while`: ブロックが falsy な区切りで `break` するので、段階70 の中心の繰り返しの証明（`arr_chunk_p_yieldsK`）を、段階69 の
  `arr_chunk_p_stopsF` と同じように、途中で止まりうる形（`PackStopsW`）に書き直した `arr_chunk_p_stopsK` が要る。区切りを渡す所
  （ふつうのキーで区切りが変わるとき、nil・`:_separator` でためている区切りを閉じるとき、`:_alone` の前に閉じるときと `:_alone` の区切り、
  最後に残った区切り）のそれぞれに `break` の場合を足した。`:_alone` の前にためている区切りがあると1つの要素で2回渡すので、
  1回目のあとに止まる場合と2回目のあとに止まる場合の両方がある。外側の `%chunk_y`・`%each_pack` は段階69 の `chunkStopsW_fwd` で
  そのまま重ね（`arr_chunk_y_stopsK`・`enumr_chunk_pack_stopsK`・`enumr_chunk_packSK`）、`enumr_take_while_sel` で `enumr_chunk_take_whileK`
- 区切りの中身: `chunkRunsK_mem`（区切りの中の要素 `x` について、組 `(区切りのキー, x)` が元のキーと要素の組の列に入っている）。
  メソッドの仕様で「キーが `:pos` の区切りの要素はどれも正」のように、区切りのキーから中身の性質を言うのに使う

## 例（`tests/programs/chunk_key_while.rb`、`Specs/ChunkKeyWhile.lean`）

- `head_pos_runs`: `xs.chunk { |x| x == 0 ? nil : (x > 0 ? :pos : :neg) }.take_while { |k, _v| k == :pos }`。返す区切りはどれもキーが
  `:pos` で、中の要素はどれも `xs` の正の要素（`head_pos_runs_spec`）
- `after_pos_runs`: 同じ区切りの `drop_while { |k, _v| k == :pos }`。`head_pos_runs` の区切りのあとにつなぐと区切り全体になり、
  先頭の区切りは（あれば）キーが `:pos` でない（`after_pos_runs_spec`）
- `split_runs`: `xs.chunk { |x| x.even? ? :even : :odd }.partition { |_k, v| v.size >= 2 }`。組の1つ目の区切りはどれも長さ2以上、
  2つ目はどれも要素1つ、中の要素の偶奇はキーどおりで、2つの数の和は区切りの数（`split_runs_spec`）
- 全体の出力（`:_alone` を返す `chunk` の `take_while`、`:_separator` を返す `chunk` の `drop_while` を含む）は `program_output`

Spinel は nil・`:_separator` などをふつうのキーとして扱う（`reports/2026-12-03-chunk-special-keys.md`。`head_pos_runs` と
`after_pos_runs` の出力が CRuby と違う）ので、`chunk_key_while.rb` には `# spinel-bug:` をつけた。CRuby と意味論は一致する。

## 対象外にしたもの・次の候補

- `_` で始まるほかの Symbol を返したときの RuntimeError の一般の仕様（意味論にはある）
- 組み込みの Hash の値を渡す `find_index(obj)` の一般の仕様
- `chunk` の Enumerator の `filter_map`・`each_with_index` など、まだ `PlainKey` の形もない Enumerable のメソッド
