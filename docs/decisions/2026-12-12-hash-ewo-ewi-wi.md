# Hash の each_with_object・each_with_index の Enumerator に with_index・each_with_object を重ねる（2026-12-12）

## 背景

docs/decisions/2026-12-12-hash-slice-cons-ewo-wi.md では、Hash の `each_slice(k)`・`each_cons(k)` の Enumerator に
`each_with_object(memo)` と `with_index(off)` を両方重ねた形の仕様を書いた。Hash の `each_with_object(memo)`・`each_with_index`・
`each` の Enumerator そのもの（区切り・窓を通さない形）に同じ重ね方をした仕様はまだなかった。

Hash の Enumerator の `%each_pack` の約束（`hash_ewo_pack_stopsETX`・`hash_ewi_pack_stopsETX`・`hash_wi_chunkStopsETX`）は、
区切り・窓の版と同じく回しているあいだだけ Hash の番地を書き換える `ChunkStopsETX` なので、前の段階の `wi_chunkStopsETX`・
`ewo_enumr_chunkStopsETX` をそのまま重ねられる。

## 決めたこと

意味論は変えていない。補題のファイル `HashEwoEwiWiLemmas` を足した。

- `hashEwoR_mono`・`hashEwiR_mono`: 組の関係（`[組の配列, memo]`・`[組の配列, 番号]`）はヒープの末尾に足しても保たれる
- `hash_ewo_wi_chunkStopsETX`: `h.each_with_object(g).with_index(off)`。`i` 番目に組 `[[組, g], off + i]` を渡す。
  `each_with_index` は `with_index(0)` と同じ Enumerator を作るので `off = 0` で使える
- `hash_ewi_ewo_chunkStopsETX`: `h.each_with_index.each_with_object(g)`。`i` 番目に組 `[[組, i], g]` を渡す
- `hash_wi_ewo_chunkStopsETX`: `h.each.with_index(off).each_with_object(g)`。`i` 番目に組 `[[組, off + i], g]` を渡す

どれも1行の合成で、新しい約束は要らなかった。

仕様は tests/programs/hash_ewo_ewi_wi.rb（`Specs/HashEwoEwiWi`）に書いた。前の段階と同じく `B` を真にして、どの仕様も「Hash は元のまま」を
結論に入れた。

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `hash_ewo_wi_collect_call` | `m = []; h.each_with_object(m).with_index(1).any? { \|(kv, w), i\| break nil if kv[1] < 0; w << kv[1]; kv[1] > t + i }; m.size` | 足した数（`firstStopVal`） |
| `hash_ewi_ewo_count_call` | `m = []; h.each_with_index.each_with_object(m).count { \|(kv, i), w\| break -1 if kv[1] < 0; w << kv[1]; kv[1] > w[0] }` | `breakCntVal`（値が最初の組の値より大きい組の数、値が負の組があれば -1） |
| `hash_wi_ewo_index_call` | `m = []; h.each.with_index(o).each_with_object(m).find_index { \|(kv, i), w\| break nil if kv[1] > t; w << i; kv[1] == u }; m.size` | 足した数（`firstStopVal`） |
| `hash_ewo_ewi_find_call` | `m = []; h.each_with_object(m).each_with_index.find { \|(kv, w), i\| break nil if kv[1] < 0; w << kv[1]; kv[1] > t }` | nil か、組 `[[組, memo], i]`（`HashKvMemoIdxAt`。組の配列の中身は `h` の `i` 番目の組） |

CRuby・Spinel・意味論の出力は一致した。
