# 段階74: キーつき `chunk` の `each_with_index`・`filter_map` と、予約された Symbol の例外の広げ（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階73 の「次の候補」から、
キーつき `chunk` の Enumerator の `each_with_index`・`filter_map` と、予約された Symbol のキーの RuntimeError を
`to_a`・`select`・`filter_map`・`partition` に広げることを選んだ。意味論（`Eval.lean`）・`harness/ast.rb`・凍結した主張は変えていない。

## 見送ったもの: 組み込みの Hash の値を渡す `find_index(obj)`

CRuby の `{1 => 2}.find_index([1, 2])` は 0。Hash の Enumerable の本体は組ごとに新しい配列 `[k, v]` を作って `obj` と `==` で比べるが、
意味論は番地の違う配列どうしの `==`（`Array#==` の要素ごとの比べ方）を対象外にしている（`Eval.lean` の `objEq`）。
配列でない `obj`（Integer など）とはどの組も等しくないので nil を返し、意味論も nil を返すが、意味のある使い方（`[k, v]` を渡す形）は
いつも意味論の対象外になる（`bin/balas run` で `{1 => 2}.find_index([1, 2])` が LeanOutOfModel になるのを確かめた）。
意味論に `Array#==` を足すまで一般の仕様は立てない（次の候補に残す）。

## 一般の仕様（`ChunkKeyIndexLemmas.lean`）

- `enumr_each_with_index_yields`: Enumerator の `each_with_index`（`enumrOwnMethods` の本体。覚えたメソッドが `map` などの値を使う
  もの `enumrValueKinds` なら対象外）は、`enumrWithIndexE 0` で `%each_pack` を回し、受けた値と添字 `%i` をブロックに渡す。
  `%each_pack` が `n` 個の値を順に渡す（`ChunkYields`）なら、ブロックは `i` 番目の値と `.int i` を受ける。前提は覚えたメソッドの
  名前が `enumrValueKinds` に合わないこと（`patsMatch ... = .ok false`）と、Spinel のモードでは `n < 2^63 - 1`（添字を足すため）
- `enumr_chunk_each_with_indexK`: キーが `ChunkKey`（段階70）の `chunk` の場合。区切りの数は要素の数以下（`chunkRunsK_length_le`）
  なので、前提は要素の数で書く
- `enumr_chunk_filter_mapK`: 段階65 の `enumr_chunk_filter_map` のキーを `ChunkKey` に広げた形（`enumr_filter_map_yieldsW` と段階70 の `enumr_chunk_packK`）
- `enumr_to_a_errW`・`enumr_select_errW`・`enumr_filter_map_errW`・`enumr_partition_errW`: 段階73 の `enumr_map_errW` と同じ形の失敗版。
  証明は成功版（段階64〜66）の繰り返しの1回分をそのまま使い、最後の `callBlockO_ok` を `callBlockO_exc` に替える
- `enumr_chunk_to_a_errK`・`enumr_chunk_select_errK`・`enumr_chunk_filter_map_errK`・`enumr_chunk_partition_errK`: 段階73 の
  `enumr_chunk_pack_errK` を、結果の配列（`partition` は2つ）を書き換えてよい形で使う。`to_a` は、出力が変わらないことと、
  止まるまでに結果の配列に集めたのが閉じた区切り `(chunkAccK _).2` であること（`RunsAtF`）まで言う

## 例（`tests/programs/chunk_key_index.rb`、`Specs/ChunkKeyIndex.lean`）

- `runs_of_err`: `e = xs.chunk { |x| x < 0 ? :_neg : x.even? }; e.to_a` は、`xs` に負の数があれば RuntimeError で止まり、出力は変わらない
- `show_even_runs`（`each_with_index`、キーは `:even` と nil）・`long_even_sizes`（`filter_map`、キーは `:even` と `:_separator`）・
  `even_runs`（`select`）・`split_runs`（`partition`）は全体の出力（`program_output`）で確かめる

Spinel は nil・`:_separator`・`_` で始まる Symbol をふつうのキーとして扱う（`reports/2026-12-03-chunk-special-keys.md`）ので、
`# spinel-bug:` をつけた。CRuby と意味論は一致する。

## 次の候補

- 意味論に `Array#==`（要素ごとの比べ方）を足し、Hash の `find_index(obj)`・`include?([k, v])` を扱う
- `reject`・`each_with_index`・`take_while`・`drop_while` の失敗版（同じ形で足せる）
- `chunk_while`・`slice_when` の Enumerator の `each_with_index`（`enumr_each_with_index_yields` に `%chunk_while_y` などを渡す）
