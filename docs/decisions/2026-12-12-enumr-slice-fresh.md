# Hash の each_with_object の Enumerator に each_slice を重ねる（2026-12-12）

## 背景

docs/decisions/2026-12-12-hash-slice-cons-ewo.md では `h.each_slice(k).each_with_object(m)` の順（区切りを作ってから memo を添える）の
仕様を書いた。次は逆の順 `h.each_with_object(m).each_slice(k)` に広げる。この順では区切りの値が `[[k, v], m]` の配列で、
`s[0][1]` が memo そのものになる。

これまでの Enumerator の `each_slice` の補題（`enumr_each_slice_stopsGEF` など）は、中の Enumerator が渡す値を決まった列 `ys`
（`seqR ys`）で言う形だった。Hash の `each_with_object` の Enumerator は、回すたびに新しい配列 `[k, v]` と `[[k, v], m]` を作って
渡すので、値は前もって決まった列にならない。さらに `each_slice` は受けた値を組み立てかけの区切りの配列にためておき、`k` 個そろうと
まとめて渡す。ためた値が指す配列が、そのあとの書き換え（組み立てかけの区切りの配列への `<<`、ブロックによる memo への `<<`）で
崩れないことを言う必要がある。

## 決めたこと

意味論は変えていない。

- 約束ごと `ChunkStopsETXM`（`TmpWriteFreshProtocol`）: `ChunkStopsETX` の値の関係 `R i H v` に、その回の始まりのヒープの長さ `M` を
  足した形 `R i M H v`。値が「その回の始まりより後ろ」に作られたと言える。`M` を存在で忘れると `ChunkStopsETX`
  （`chunkStopsETX_of_ETXM`）
- Hash の `each_with_object` の Enumerator の `%each_pack` の補題を `hash_ewo_pack_stopsETXIM`（`ChunkStopsETXM` の形）に強め、
  これまでの `hash_ewo_pack_stopsETXI` はその系として残した
- `enumr_each_slice_stopsETXM`（`EnumrSliceFreshLemmas`）: 中の Enumerator が `ChunkStopsETXM` の形で値を渡し、その値の関係が
  「その回の始まりより前の番地だけを書き換えても崩れない」（`hstab`）とき、`each_slice(n)` の Enumerator の `%each_pack` は
  `ChunkStopsETX` の形で区切りを渡す。区切りの関係は `heldSliceR`（区切りの配列の `t` 番目が中の `j * n + t` 番目の値の関係を満たす）
- 上のために `slice_blk_runEQH`（`EnumrSliceNextLemmas`）の前提に「`j = i / n`」を、結論に「区切りがそろわない回は `%r` を変えない」を
  足した（補題の主張を強めた。使っている `slice_blk_runEQ`・`slice_blk_stepBH` は合わせて直した）
- `hash_ewo_slice_chunkStopsETX`: 上を Hash の `each_with_object` の Enumerator に当てはめた形。`heldEwo_at` で区切りの `t` 番目の
  `[組の配列, memo]` と組の配列の中身を取り出す

仕様は tests/programs/hash_ewo_slice_memo.rb（`Specs/HashEwoSliceMemo`）に書いた。書き換えてよい番地 `W` に memo の番地を入れ、
不変条件に「`i` 回目までの memo の中身」（`memoVals`）を入れる。区切りと `[組の配列, memo]`・組の配列は memo より後ろに作られるので、
memo への `<<` で崩れない。

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `hash_ewo_slice_collect_until_call` | `m = []; h.each_with_object(m).each_slice(k).any? { \|s\| break nil if s[0][0][1] < 0; s[0][1] << s[0][0][1]; s[0][0][1] > t }; m.size` | 足した数（`firstStopVal`） |
| `hash_ewo_slice_count_over_first_call` | `m = []; h.each_with_object(m).each_slice(k).count { \|s\| break -1 if s[0][0][1] < 0; s[0][1] << s[0][0][1]; s[0][0][1] > s[0][1][0] }` | `breakCntVal`（最初の値が `h` の最初の値より大きい区切りの数、負の区切りがあれば -1） |
| `hash_ewo_slice_collect_index_call` | `m = []; h.each_with_object(m).each_slice(k).find_index { \|s\| break nil if s[0][0][1] > t; s[0][1] << s[0][0][1]; s[0][0][1] == u }; m.size` | 足した数（`firstStopVal`） |
| `hash_ewo_slice_find_call` | `m = []; h.each_with_object(m).each_slice(k).find { \|s\| break nil if s[0][0][1] < 0; s[0][1] << s[0][0][1]; s[0][0][1] > t }` | nil か、見つけた区切り（`HashSliceMemoAt`。`j` 番目は `[h の i * k + j 番目の組, memo]`） |

CRuby・Spinel・意味論の出力は一致した。

## 残したこと

- `each_cons` を同じ順で重ねる形（`h.each_with_object(m).each_cons(k)`）。`each_cons` は値を窓の配列に持ち続けて先頭を捨てるので、
  `enumr_each_cons` の補題にも `ChunkStopsETXM` の形が要る
- `each_with_index` の Enumerator に重ねる形（`h.each_with_index.each_slice(k)`）。固定した版の Spinel はこの呼び出しを受けつけない
  ので、CRuby と意味論だけで比べることになる
