# 受け手が Hash で memo も Hash の each_with_object の Enumerator（2026-12-12）

## 背景

docs/decisions/2026-12-12-ewo-enumr-hash-memo.md では、Range・配列の `each_with_object({})` の Enumerator のブロックが memo の Hash に
組を足す形を書いた。受け手が Hash の `each_with_object(memo)` の Enumerator（`hash_ewo_pack_stopsETX`）では、memo を配列にした形
（docs/decisions/2026-12-12-hash-ewo-ewi-wi.md）はあったが、memo を Hash にした形はなかった。

## 決めたこと

意味論も補題のファイルも変えていない。仕様だけを足した。`hash_ewo_pack_stopsETX` の書き換えてよい番地 `W` に memo の Hash の番地を入れ、
受け手の Hash の番地（回している間に耐える番地 `TW`）とは違うことを不変条件の保存に使う。memo の Hash の組は Range・配列の形と同じく
`memoPairs f w i`（`i` 回目までに足した組を足した順に並べた列）で言う。キーは、受け手の Hash のキー（どれも違うことを前提に置く）か、
その時点の memo の組の数 `w.size` にした。`break` のあとも受け手の Hash が元のままであることを言うため、`%each_pack` の約束は
`B := True` で使う。

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `hash_copy_until_call` | `m = {}; h.each_with_object(m).any? { \|kv, w\| break nil if kv[1] < 0; w[kv[0]] = kv[1]; kv[1] > t }; m.size` | 写した組の数（`firstStopVal`） |
| `hash_count_over_first_h_call` | `m = {}; h.each_with_object(m).count { \|kv, w\| break -1 if kv[1] < 0; w[w.size] = kv[1]; kv[1] > w[0] }` | `breakCntVal`（最初の組の値より大きい値の組の数、負の値があれば -1） |
| `hash_copy_index_call` | `m = {}; h.each_with_object(m).find_index { \|kv, w\| break nil if kv[1] > t; w[kv[0]] = kv[1]; kv[0] == u }; m.size` | 写した組の数（`firstStopVal`） |
| `hash_keys_find_call` | `m = {}; h.each_with_object(m).find { \|kv, w\| break nil if kv[1] < 0; w[w.size] = kv[0]; kv[1] > t }` | nil か、組 `[[k, v], memo]`（memo は番号 `j ≤ i` から `j` 番目のキーへの対応、`HashKvHashMemoAt`） |

どの仕様も、受け手の Hash が元のままであることも結論に入れた。仕様は tests/programs/hash_ewo_hash_memo.rb
（`Specs/HashEwoHashMemo`）に書いた。CRuby・Spinel・意味論の出力は一致した。

受け手の Hash のキーをそのまま写す形は、キーがどれも違うことを前提に置いた。Hash の意味論は組の列にキーの重なりがないことを
持っていないので、この前提は呼ぶ側が示す。
