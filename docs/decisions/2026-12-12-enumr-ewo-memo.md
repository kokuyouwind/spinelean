# Enumerator に重ねた each_with_object の Enumerator で memo を書き換える（2026-12-12）

## 背景

docs/decisions/2026-12-12-ewo-enumr-memo.md では、配列・Range の `each_with_object(memo)` の Enumerator（受け手が配列・Range）で、
ブロックが memo の配列を書き換えてから `break` で抜ける形を `any?`・`count`・`find_index`・`find` に広げた。次は、受け手が
`each_slice(k)`・`each_cons(k)` の Enumerator の形（`xs.each_slice(k).each_with_object(m).any? { |s, w| ... }`）に広げる。

受け手が Enumerator の `each_with_object(memo)`（ブロックなし）は、受け手の Enumerator と `each_with_object` と memo を覚えた Enumerator
になる。その `%each_pack` は受け手の Enumerator の `each_with_object(memo)`（Enumerable の本体。`each` の代わりに `%each_pack` を回す）を
組の配列 `[x, memo]` を `yield` するブロックつきで呼ぶ。この形の約束（Enumerator の値の列）はまだなかった。

## 決めたこと

意味論は変えていない。補題のファイル `EwoEnumrLemmas` を足した。

- `ewo_enumr_chunkStopsETXSG`: 中の Enumerator の `%each_pack` の約束（`ChunkStopsETXSG`）から、`each_with_object(memo)` の Enumerator の
  `%each_pack` の約束を出す。`with_index` の Enumerator の `wi_chunkStopsETXSG` と同じ2段の形で、添字の代わりにいつも同じ memo を渡す。
  `i` 番目の値は新しい組の配列 `[x, memo]`（`ewoRF`。`x` は中の Enumerator の `i` 番目の値）
- `ewo_enumr_chunkStopsE`: その `ChunkStopsE` の系。中の Enumerator は何でもよいので、`each_slice`・`each_cons` のほか、
  `with_index` などの Enumerator の上の `each_with_object` にも使える
- `enumr_each_with_object_enumr`: `e.each_with_object(g)`（ブロックなし）が Enumerator を作る
- `arr_slice_ewo_chunkStopsE`・`arr_cons_ewo_chunkStopsE`・`range_slice_ewo_chunkStopsE`・`range_cons_ewo_chunkStopsE`: 中が配列・Range の
  `each_slice(n)`・`each_cons(n)` の場合

仕様は tests/programs/arr_range_slice_cons_ewo_memo.rb（`Specs/ArrRangeSliceConsEwoMemo`）に書いた。どれも書き換えてよい番地 `W` に
memo の配列の番地を入れ、繰り返しの不変条件に「`i` 回目までの memo の中身」（`memoVals`）を入れる。区切り・窓の配列は memo より後ろの
番地にあるので、ブロックが memo を書き換えたあとに `s[0]` を読んでも中身は変わらない（`arrGet_set_ne`）。

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `slice_collect_until_call` | `m = []; xs.each_slice(k).each_with_object(m).any? { \|s, w\| break nil if s[0] < 0; w << s[0]; s[0] > t }; m.size` | 足した数（`firstStopVal`） |
| `cons_count_over_first_call` | `m = []; xs.each_cons(2).each_with_object(m).count { \|s, w\| break -1 if s[0] < 0; w << s[0]; s[1] > w[0] }` | `breakCntVal`（2つ目が先頭より大きい窓の数、先頭が負の窓があれば -1） |
| `range_slice_collect_index_call` | `m = []; (lo..up).each_slice(k).each_with_object(m).find_index { \|s, w\| break nil if s[0] > t; w << s[0]; s[0] == u }; m.size` | 足した数（`firstStopVal`） |
| `range_cons_find_call` | `m = []; (lo..up).each_cons(2).each_with_object(m).find { \|s, w\| break nil if s[0] < 0; w << s[1]; s[1] > t }` | nil か、組 `[窓, memo]`（`WinMemoAt`） |

CRuby・Spinel・意味論の出力は一致した。

`with_index` を重ねた形（`xs.each_with_object(m).with_index(1)` や `xs.each_slice(2).with_index.each_with_object(m)`）は、ブロックの引数を
`|(x, w), i|` と分けて書くのが自然で、分けて受ける引数の仕様の例はまだないので、この段階では仕様の例を書かなかった（補題はそのまま使える）。
