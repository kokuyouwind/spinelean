# Hash の each_slice・each_cons に重ねた each_with_object の Enumerator で memo を書き換える（2026-12-12）

## 背景

docs/decisions/2026-12-12-enumr-ewo-memo.md では、配列・Range の `each_slice(k)`・`each_cons(k)` の Enumerator に重ねた
`each_with_object(memo)` の Enumerator で、ブロックが memo を書き換えてから `break` で抜ける形の仕様を書いた。次は受け手が Hash の形
（`h.each_slice(k).each_with_object(m).any? { |s, w| ... }`）に広げる。

配列・Range の版は中の Enumerator の約束が `ChunkStopsE`（受け手の番地を書き換えない）だったので `ewo_enumr_chunkStopsE` を使えた。
Hash の `each_slice`・`each_cons` の Enumerator は、回しているあいだだけ Hash の番地（動いている `each` の数）を書き換える
（`hash_slice_enumr_chunkStopsETX` の `T` が Hash の番地）ので、`ChunkStopsE` の形にはならない。

## 決めたこと

意味論は変えていない。補題のファイル `HashSliceConsEwoLemmas` を足した。

- `hash_slice_ewo_chunkStopsETX`・`hash_cons_ewo_chunkStopsETX`: 中の Hash の Enumerator の `ChunkStopsETX` を `chunkStopsETXSG_of_ETX` で
  `ewo_enumr_chunkStopsETXSG` に入れ、`chunkStopsETX_of_ETXSG` で戻す。`B`・`X` も `T`（Hash の番地）もそのまま残るので、`break` で
  抜けたあとに Hash が元に戻ることも言える
- `assocSliceR_atL`・`assocConsR_atL`: `assocSliceR_at`・`assocConsR_at` に、区切り・窓と組の配列の番地が `L0` 以上であることを足した形。
  ブロックが memo（`L0` より前の番地）を書き換えたあとに `s[1][1]` を読んでも、組の配列は変わらないと言うのに使う

仕様は tests/programs/hash_slice_cons_ewo_memo.rb（`Specs/HashSliceConsEwoMemo`）に書いた。配列・Range の版と同じく、書き換えてよい番地
`W` に memo の番地を入れ、不変条件に「`i` 回目までの memo の中身」（`memoVals`）を入れる。不変条件は回しているあいだの Hash の書き換え
（`T`）に耐える必要があるが、memo の番地は Hash と違うので `HeapUpd.arrGet` でそのまま言える。`B` を真にして、どの仕様も「Hash は元のまま
（`hashGet` が同じ組の列・既定値・動いている `each` の数 0）」を結論に入れた。

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `hash_slice_collect_until_call` | `m = []; h.each_slice(k).each_with_object(m).any? { \|s, w\| break nil if s[0][1] < 0; w << s[0][1]; s[0][1] > t }; m.size` | 足した数（`firstStopVal`） |
| `hash_cons_count_over_first_call` | `m = []; h.each_cons(2).each_with_object(m).count { \|s, w\| break -1 if s[0][1] < 0; w << s[0][1]; s[1][1] > w[0] }` | `breakCntVal`（2つ目の値が最初の値より大きい窓の数、最初の値が負の窓があれば -1） |
| `hash_slice_collect_index_call` | `m = []; h.each_slice(k).each_with_object(m).find_index { \|s, w\| break nil if s[0][1] > t; w << s[0][1]; s[0][1] == u }; m.size` | 足した数（`firstStopVal`） |
| `hash_cons_find_call` | `m = []; h.each_cons(2).each_with_object(m).find { \|s, w\| break nil if s[0][1] < 0; w << s[1][1]; s[1][1] > t }` | nil か、組 `[窓, memo]`（`HashWinMemoAt`。窓は `readPairs` で読み戻すと `h` の `i` 番目からの2組） |

CRuby・Spinel・意味論の出力は一致した。
