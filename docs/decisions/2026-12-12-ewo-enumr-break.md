# 配列・Range の each_with_object の Enumerator を break で抜ける（2026-12-12）

## 背景

配列・Range の `each_with_object(memo)` の Enumerator の `%each_pack`（`arr_ewo_pack_stopsE`・`range_ewo_pack_stopsE`。
docs/decisions/2026-12-08-ewo-pack-stops.md）は、`count`・`any?`・`map`・`uniq` などに重ねて使ってきたが、利用者のブロックが
`break` で抜ける形と、ブロックが memo を書き換える形の仕様はまだなかった。Hash の `each_with_object` では両方とも
`hash_ewo_pack_stopsETX` などで書いている。

## 決めたこと

意味論も補題も変えていない。仕様だけを足した。`%each_pack` の約束は例外で抜けてよい形（`ChunkStopsE`）なので、
`chunkStopsETX_of_B (chunkStopsETB_of_ET (chunkStopsET_of_E _))` で `break` を通す約束（`B`・`X` は偽）にして、
`enumr_pred_twoTXB`・`enumr_count_twoTX`・`enumr_find_index_twoTXB` に渡す。

memo を書き換えるブロックでは、`ChunkStopsE` の書き換えてよい番地 `W` に memo の配列の番地を入れる。受け手の配列と
Enumerator の番地は memo より前・後ろにあるので `W` に入らない。繰り返しの不変条件に「`i` 回目までの memo の中身」を入れると、
`any?` が true で止まったときと `break` で抜けたときの memo の中身も決まる（約束の `TW` は空なので、不変条件はヒープの
末尾への追加で崩れないことだけを示せばよい）。

仕様は tests/programs/arr_range_ewo_break.rb（`Specs/ArrRangeEwoBreak`）に書いた。

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `arr_ewo_any_brk_call` | `xs.each_with_object(k).any? { \|x, m\| break x if x < 0; x > m }` | `breakPredVal`（負の要素ならその要素） |
| `arr_ewo_count_brk_call` | `xs.each_with_object(k).count { \|x, m\| break -1 if x == 0; x > m }` | `breakCntVal`（0 があれば -1） |
| `range_ewo_index_brk_call` | `(lo..up).each_with_object(k).find_index { \|x, m\| break nil if x < 0; x == m }` | `breakIdxVal` |
| `range_ewo_all_brk_call` | `(lo..up).each_with_object(k).all? { \|x, m\| break x if x == 0; x < m }` | `breakPredVal`（0 なら 0） |
| `collect_until_call` | `m = []; xs.each_with_object(m).any? { \|x, w\| break nil if x < 0; w << x; x > t }; m.size` | 足した数（`firstStopVal`。負で止まればその位置、`t` より大きい要素で止まればその位置 + 1、どちらもなければ長さ） |

CRuby・Spinel・意味論の出力は一致した。
