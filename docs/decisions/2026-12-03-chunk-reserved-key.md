# 段階73: `chunk` のキーが `_` で始まるほかの Symbol のときの RuntimeError（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階72 の「次の候補」から、
`chunk` のブロックが `_` で始まるほかの Symbol（`:_alone`・`:_separator` でないもの）を返したときの RuntimeError の一般の仕様を選んだ。
意味論（`Eval.lean` の `enumChunkPE`）は段階50 から CRuby の `chunk_ii` どおり例外を起こしていて、変えていない。
`harness/ast.rb`・凍結した主張も変えていない。

## CRuby の振る舞い

enum.c の `chunk_ii` は、要素ごとにキーを求め、`:_alone`・`:_separator`・nil でない Symbol で名前が `_` で始まるものなら
`rb_raise(rb_eRuntimeError, "symbols beginning with an underscore are reserved")` で止まる。それまでに閉じた区切りは、
`each` のブロック（`map` なら集める処理）にもう渡している。ためている途中の区切り（例外を起こした要素の前の、まだ閉じていない区切り）は渡さない。
`[1, 3, 2, 4, -5, 7].chunk { |x| x < 0 ? :_neg : x.even? }.each { ... }` は `[false, [1, 3]]` だけを渡して止まる（`[true, [2, 4]]` は渡さない）。

## 一般の仕様（`ChunkReservedLemmas.lean`）

- `ReservedSym s`: `_` で始まり、`_alone`・`_separator` でない名前。`chunkReservedError` はその例外
- `ChunkErrW W run P h n R E`: `ChunkYieldsW`（段階63）の失敗版。ブロックが `n` 回成功するなら、`run` は `n` 個を渡したあと失敗 `E` で止まる。
  止まったときの状態は、`env`・`frames` を除いて（ヒープと出力について）不変条件 `J n` を満たす。例外で抜けると、途中の
  ブロックを渡した呼び出し（`callBlockO` の `excFix`）が呼び出し元の変数の積みを戻すので、`env`・`frames` は言わない
- `arr_chunk_p_errK`: 中心の繰り返し（`%chunk_p`）。先頭の `ks.length` 個の要素のキーが `ChunkKey`（段階70）、次の要素のキーが
  予約された Symbol なら、閉じた区切り `(chunkAccK (ks.zip ys)).2` を渡したあと `chunkReservedError` で止まる。キーの Proc の仕様は
  止まる要素までしか求めない（後ろの要素で Proc が何をしてもよい）。証明は段階70 の `arr_chunk_p_yieldsK` の繰り返しの1回分を
  そのまま使い（添字が `ks.length` より前）、`ks.length` 番目で例外の場合を足して、段階50 の `each_arr_stops` の失敗の側で抜ける
- 受け渡しの段: `chunkErrW_fwd`（段階63 の `chunkYieldsW_fwd` の失敗版）で `%chunk_y`・`%each_pack`・`each` に重ねる
  （`arr_chunk_y_errK`・`enumr_chunk_pack_errK`・`enumr_chunk_each_errK`）
- `map`: `enumr_map_errW`（段階63 の `enumr_map_yieldsW` の失敗版）から `enumr_chunk_map_errK`

渡す値の性質は、全体の区切り `chunkRunsK` ではなく閉じた区切り `(chunkAccK _).2` で言う（`runRF_done`）。

## 例（`tests/programs/chunk_reserved.rb`、`Specs/ChunkReserved.lean`）

- `run_sizes`: `xs.chunk { |x| x < 0 ? :_neg : x.even? }.map { |_k, v| v.size }`。`xs` に負の数があれば RuntimeError で止まり、
  出力は変わらない（`run_sizes_err`）。最初の負の数の位置（`List.findIdx`）までのキーは true / false
- `show_runs`: 同じ区切りを `each` で1つずつ出す。全体の出力（`rescue RuntimeError => e` で `e.message` を出す）は `program_output`

Spinel は `_` で始まる Symbol もふつうのキーとして扱う（`reports/2026-12-03-chunk-special-keys.md`）ので、`# spinel-bug:` をつけた。
CRuby と意味論は一致する。

## 対象外にしたもの・次の候補

- `to_a`・`select`・`partition` など、ほかの Enumerable のメソッドの失敗版（`enumr_map_errW` と同じ形で足せる）
- `.to_a` をすぐにつけた `x.chunk { ... }.to_a`（段階50 の `%chunk`。一般の仕様はまだない）
- 組み込みの Hash の値を渡す `find_index(obj)`、キーつき `chunk` の `filter_map`・`each_with_index`
