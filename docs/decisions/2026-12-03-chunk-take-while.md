# 段階69: `chunk`・`chunk_while`・`slice_when` の Enumerator の `take_while` と区切りの極大性（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階68 の「次の候補」から、
`chunk`・`slice_when` の Enumerator の `take_while` と、`select` の仕様に区切りの極大性を足すことを選んだ。
意味論（`Eval.lean`）・`harness/ast.rb`・凍結した主張は変えていない（意味論はすでに `take_while` を扱えていて、足りないのは証明だけだった）。

## 証明（`ChunkTakeWhileLemmas.lean`）

Enumerator の `take_while`（段階66 の `enumr_take_while_stopsW`）は、ブロックの値が truthy でない値が来たら `break` で `%each_pack` を
抜ける。`chunk` などの Enumerator の `%each_pack` は、組の配列の `%chunk_y` を経て `%chunk_p` の中の `each` から区切りを渡すので、
外のブロックの `break` がこの3段を素通りすることを示した。

- `ChunkStopsW`: 段階66 の `PackStopsW` に、呼び出す状態の前提 `P` を足したもの
- `chunkStopsW_fwd`: 受け取った値をそのまま `yield` するブロック `|%x| yield %x` をつけて呼び出しを重ねても、途中で止まりうる形は保たれる。
  `break` の行き先（`brkOut d`）はもっと外の呼び出し（`d` が呼び出しの時点の `frames` の長さより小さい）なので、間の `callBlockO` は止まったまま素通りする
- `arr_chunk_p_stopsF`・`arr_slice_p_stopsF_v`: 区切りを作る本体。段階64・67 の `arr_chunk_p_yieldsF`・`arr_slice_p_yieldsF_v` の証明に、
  区切りを渡したところ（繰り返しの途中と最後）で外のブロックが `break` する場合を足したもの。`each` の中で止まる形は段階50 の `each_arr_stops`
- `arr_chunk_y_stopsF`・`enumr_chunk_pack_stopsF`・`arr_slice_y_stopsF_v`・`enumr_slice_pack_stopsF_v`・`enumr_chunk_packS`・`enumr_slice_packS_v`: 外側の2段
- `enumr_take_while_sel`: **Enumerator の `take_while` の、ブロックの値が渡す値ごとに決まる場合**。結果は `rs.takeWhile sel` を表す（`enumr_drop_while_sel` と同じ形）
- `enumr_chunk_take_while`・`enumr_slice_take_while_v`: `chunk`・`chunk_while`・`slice_when` の Enumerator の `take_while`

既存の `ChunkYieldsW` の補題は消さずに残した（止まらない形は、止まりうる形の特別な場合として `chunkYieldsW_of_packStopsW` で出せる）。

### 区切りの極大性（両どなりの形）

段階62 の `sliceRuns_covers` は「となりどうしで切れていない連続した部分は、どれかの区切りより長くない」という形だった。今回は、
区切りそのものが両どなりで切れていることを示した。

- `sliceRuns_bnd`: となりあう区切りの境目（前の区切りの最後と次の区切りの最初）では、いつも `cut` が真
- `sliceRuns_maximal`: どの区切り `r` も、元の列を `l ++ r ++ m` と分けたとき、`l` の最後と `r` の最初、`r` の最後と `m` の最初で `cut` が真
  （つまり、それ以上どちらにも伸ばせない）

## 例（`tests/programs/chunk_take_while.rb`、`Specs/ChunkTakeWhile.lean`）

- `long_head_runs`: `xs.chunk { |x| x.even? }.take_while { |_k, v| v.size >= 2 }` は、偶奇をキーにした区切りの先頭から続く長さ2以上のもの
- `long_ascent_prefix`: `xs.slice_when { |a, b| b <= a }.take_while { |r| r.size >= 2 }` は、増えていく区切り（`ascRuns`）の先頭から続く長さ2以上のもの
- `ascRuns_maximal`・`long_ascent_prefix_spec`: 返す区切りはどれも `xs` の長さ2以上の狭義に増えていく連続した部分で、左どなりは最初の要素以上、
  右どなりは最後の要素以下（どちらにも伸ばせない）
- `long_ascents_maximal`: 段階65 の `long_ascents`（`select`）の仕様に、同じ極大性を足したもの（`Specs.SliceMap.long_ascents_call` から出す）
- 全体の出力（`chunk_while` の `take_while`、`chunk` の区切りを1つの引数で受ける形、`take_while` が止まったあとブロックを呼ばないこと）は `program_output`

`chunk_take_while.rb` は CRuby・Spinel・意味論で一致する。

## 対象外にしたもの・次の候補

- Symbol・nil を返すキーの `chunk`（`:_alone`・`:_separator`・nil は意味論にあるが、補題はキーが `PlainKey` の形だけ）
- 組み込みの Range・Hash の `take_while`・`drop_while` の一般の仕様、ブロックが配列を書き換える形の Array の `take_while`・`drop_while` の仕様
- `chunk` の区切りの極大性（となりあう区切りのキーが違うことは段階63 の `chunkRuns_keys_adj` にある）
