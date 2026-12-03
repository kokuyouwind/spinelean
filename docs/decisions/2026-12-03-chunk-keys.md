# 段階70: `chunk` のブロックが Symbol・nil・`:_separator`・`:_alone` を返す場合（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階69 の「次の候補」から、
`chunk` のキーに Symbol と特別な値（nil・`:_separator`・`:_alone`）を許す一般の仕様を選んだ。
意味論（`Eval.lean`）・`harness/ast.rb`・凍結した主張は変えていない。意味論の `chunk`（段階50 の `enumChunkE`、段階60 の
`enumChunkPE`）は CRuby の `chunk_ii` どおりに特別な値を扱えていて、足りないのは証明だけだった。

## CRuby の `chunk` のキー（enum.c の `chunk_ii`）

- nil か `:_separator`: その要素を捨てる。ためている区切りがあれば、そこで閉じる
- `:_alone`: その要素だけの区切り `[:_alone, [x]]` を作る。ためている区切りは先に閉じる（`:_alone` が続いても1つずつ）
- ほかの `_` で始まる Symbol: RuntimeError（symbols beginning with an underscore are reserved）
- それ以外: ふつうのキー。同じキー（`==`）が続くあいだ同じ区切りに入れる

## モデル（`ChunkKeyLemmas.lean`）

- `chunkStepK`・`chunkRunsK`: 特別な値を含むキーの区切りのモデル。ふつうのキーの場合は段階60 の `chunkStep` に任せる
- `NormKey`: ふつうのキー。段階60 の `PlainKey`（Integer・true / false・String）に、`_` で始まらない Symbol（`OrdSym`）を足したもの
- `ChunkKey`: ブロックが返してよい値（`NormKey` と nil・`:_separator`・`:_alone`）。RuntimeError になる Symbol は含めない
- `chunkRunsK_eq_of_norm`: キーがすべて `NormKey` なら `chunkRunsK = chunkRuns`。段階60〜69 の区切りの性質（となりのキーが違う、
  キーは元のキーのどれか など）は、Symbol のキーにもそのまま使える
- 区切りの中身: `chunkRunsK_flatten`（区切りをつなぐと、キーが nil・`:_separator` でない要素の列）、`chunkRunsK_key_not_drop`
  （区切りのキーは nil・`:_separator` にならない）、`chunkRunsK_ne_nil`、`chunkRunsK_alone`（`:_alone` の区切りは要素1つ）

## 一般の仕様

- `arr_chunk_p_yieldsK`: 中心の繰り返し（`%chunk_p`）。段階64 の `arr_chunk_p_yieldsF` の証明に、キーの種類ごとの枝を足したもの。
  - ふつうのキー: Integer などは段階60 と同じ。Symbol は「`:_alone` か」「nil か `:_separator` か」「`_` で始まるか」の判定を順に計算する
    （`to_s` の先頭の文字が `_` でないことは `ordSym_index`）。2つの場合で残る目標が同じになるので、証明の後半は1つにまとめた
  - nil・`:_separator`: ためている区切りがあれば渡して閉じ、要素は捨てる
  - `:_alone`: ためている区切りがあれば渡し、続けて `[:_alone, [x]]` を渡す（1つの要素で不変条件を2つ進める）
- `arr_chunk_y_yieldsK`・`enumr_chunk_pack_yieldsK`・`enumr_chunk_each_yieldsK`・`enumr_chunk_packK`・`enumr_chunk_to_aK`・
  `enumr_chunk_selectK`・`enumr_chunk_rejectK`・`enumr_chunk_mapK`: 外側の段と Enumerator のメソッド。段階60〜64 の補題と同じ形で、
  キーの前提を `ChunkKey` に、区切りを `chunkRunsK` にしたもの
- `arr_chunk_p_yieldsF_of_K`: 段階64 の `arr_chunk_p_yieldsF` がこの一般の仕様からも従う（主張は同じ）

既存の補題（`PlainKey` の形）は消さずに残した。`partition`・`drop_while`・`take_while` の `chunk` の場合はまだ `PlainKey` の形だけ。

## 例（`tests/programs/chunk_keys.rb`、`Specs/ChunkKeys.lean`）

- `nonzero_sizes`: `xs.chunk { |x| x == 0 ? nil : true }.map { |_k, v| v.size }` は、0 で区切った 0 でない数の続きの長さ。
  長さの和は 0 でない要素の数で、どの長さも正
- `parity_keys`: `xs.chunk { |x| x.even? ? :even : :odd }.map { |k, _v| k }` は、`:even`・`:odd` の列で、となりどうしが違う
- `alone_sizes`: `xs.chunk { |x| x == 0 ? :_alone : x > 0 }.map { |_k, v| v.size }`。長さの和は `xs` の要素の数
- 全体の出力（`:_separator` を返す `chunk { ... }.to_a` を含む）は `program_output`

Spinel は特別な値をふつうのキーとして扱う（`reports/2026-12-03-chunk-special-keys.md`）ので、`chunk_keys.rb` には `# spinel-bug:` をつけた。
CRuby と意味論は一致する。

## 対象外にしたもの・次の候補

- `_` で始まるほかの Symbol を返したときの RuntimeError の一般の仕様（意味論にはある）
- `chunk` の Enumerator の `partition`・`drop_while`・`take_while` を `ChunkKey` に広げること
- 組み込みの Range・Hash の `take_while`・`drop_while` の一般の仕様
