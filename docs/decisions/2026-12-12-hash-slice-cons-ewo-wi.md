# Hash の each_slice・each_cons に each_with_object と with_index を両方重ねる（2026-12-12）

## 背景

docs/decisions/2026-12-12-hash-slice-cons-ewo.md では、Hash の `each_slice(k)`・`each_cons(k)` の Enumerator に重ねた
`each_with_object(memo)` の Enumerator で、ブロックが memo を書き換えてから `break` で抜ける形の仕様を書いた。配列・Range では、
その上にさらに `with_index`・`each_with_index` を重ねた形（docs/decisions/2026-12-12-enumr-ewo-wi.md）と、順を逆にした形
（docs/decisions/2026-12-12-enumr-wi-ewo.md）も書いてある。次はその2つの重ね方を Hash に広げる。

配列・Range の版は中の約束が `ChunkStopsE` だったので `wi_chunkStopsE`・`ewo_enumr_chunkStopsE` を重ねるだけで済んだ。Hash の区切り・窓の
Enumerator は回しているあいだだけ Hash の番地を書き換える（`ChunkStopsETX` の `T`）ので、その2つの補題は使えない。

## 決めたこと

意味論は変えていない。補題のファイル `HashSliceConsEwoWiLemmas` を足した。

- `wi_chunkStopsETX`・`ewo_enumr_chunkStopsETX`: 中の Enumerator の約束が `ChunkStopsETX` のときの `with_index(off)`・
  `each_with_object(g)` の Enumerator の `%each_pack`。`chunkStopsETXSG_of_ETX` で `ChunkStopsETXSG` に入れ、`wi_chunkStopsETXSG`・
  `ewo_enumr_chunkStopsETXSG` を通して `chunkStopsETX_of_ETXSG` で戻すだけ。`B`・`X`・`T` はそのまま残る。Hash 以外でも、中の約束が
  `ChunkStopsETX` なら使える
- `hash_slice_ewo_wi_chunkStopsETX`・`hash_cons_ewo_wi_chunkStopsETX`: `h.each_slice(k).each_with_object(g).with_index(off)`。
  `i` 番目に組 `[[区切り・窓, g], off + i]` を渡す
- `hash_slice_wi_ewo_chunkStopsETX`・`hash_cons_wi_ewo_chunkStopsETX`: `h.each_slice(k).with_index(off).each_with_object(g)`。
  `i` 番目に組 `[[区切り・窓, off + i], g]` を渡す

仕様は tests/programs/hash_slice_cons_ewo_wi.rb（`Specs/HashSliceConsEwoWi`）に書いた。Hash の each_with_object の版と同じく `B` を真にして、
どの仕様も「Hash は元のまま」を結論に入れた。ブロックの分解の引数は配列・Range の版と同じく `masgnM_vars_arr` で開く。

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `hash_slice_wi_collect_call` | `m = []; h.each_slice(k).each_with_object(m).with_index(1).any? { \|(s, w), i\| break nil if s[0][1] < 0; w << s[0][1]; s[0][1] > t + i }; m.size` | 足した数（`firstStopVal`） |
| `hash_cons_ewi_count_up_call` | `m = []; h.each_cons(2).each_with_object(m).each_with_index.count { \|(s, w), i\| break -1 if s[0][1] < 0; w << s[0][1]; s[1][1] > w[i] }` | `breakCntVal`（2つ目の値が1つ目の値より大きい窓の数、最初の値が負の窓があれば -1） |
| `hash_slice_wio_ewo_index_call` | `m = []; h.each_slice(k).with_index(o).each_with_object(m).find_index { \|(s, i), w\| break nil if s[0][1] > t; w << i; s[0][1] == u }; m.size` | 足した数（`firstStopVal`） |
| `hash_cons_wi_ewo_find_call` | `m = []; h.each_cons(2).with_index(1).each_with_object(m).find { \|(s, i), w\| break nil if s[0][1] < 0; w << s[1][1]; s[1][1] > t }` | nil か、組 `[[窓, 1 + i], memo]`（`HashWiWinMemoAt`。窓は `readPairs` で読み戻すと `h` の `i` 番目からの2組） |

CRuby・Spinel・意味論の出力は一致した。
