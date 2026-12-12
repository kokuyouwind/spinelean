# 受け手が Hash の each_with_object の Enumerator で、memo の Hash の同じキーに2度以上書く形（2026-12-12）

## 背景

docs/decisions/2026-12-12-hash-ewo-hash-memo.md では、受け手が Hash の `each_with_object({})` の Enumerator のブロックが memo の
Hash に組を足す形を書いた。そこではキーがどれも違う形（受け手の Hash のキーか、その時点の memo の組の数）に限り、受け手の Hash の
キーを写す形にはキーがどれも違うという前提を置いた。memo の同じキーに2度以上書く形は、Range・配列の受け手でだけ書いていた
（docs/decisions/2026-12-12-ewo-enumr-hash-memo-rewrite.md、`HashMemoRewriteLemmas`）。

## 決めたこと

意味論も補題のファイルも変えていない。仕様だけを足した。受け手の Hash の `%each_pack` の約束（`hash_ewo_pack_stopsETX`、
`B := True`、書き換えてよい番地は memo の Hash の番地）に、Range・配列の受け手で使った `setL` の読み直し（`lookup_setL_int`・
`length_setL_int`・`lookup_setL_cnt`）を組み合わせた。キーは受け手の組のキーや値の余りで、重なりうる。重なったキーは
`hashInsert` が値だけを置き換えるので、組の数は余りの違うものの数（`distinctCnt`）になる。キーがどれも違うという前提は要らない。

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `hash_mod_until_call` | `m = {}; h.each_with_object(m).any? { \|kv, w\| break nil if kv[1] < 0; w[kv[0] % k] = kv[1]; kv[1] > t }; m.size` | 書いた組のキーの余りの違うものの数（`firstStopVal`・`distinctCnt`） |
| `hash_parity_seen_count_call` | `m = Hash.new(0); h.each_with_object(m).count { \|kv, w\| break -1 if kv[1] < 0; r = kv[1] % 2; w[r] += 1; w[r] > 1 }` | `breakCntVal`（値の偶奇が同じ組が前にもあった組の数、負の値があれば -1） |
| `hash_residues_index_call` | `m = {}; h.each_with_object(m).find_index { \|kv, w\| break nil if kv[1] < 0; w[kv[1] % 3] = kv[0]; w.size == 3 }` | `breakIdxVal`（値の余りが 3 通りそろった位置） |
| `hash_parity_last_find_call` | `m = {}; h.each_with_object(m).find { \|kv, w\| break nil if kv[1] < 0; w[kv[1] % 2] = kv[0]; kv[1] > t }` | nil か、組 `[[k, v], memo]`（memo は `setL` で書いた余りからキーへの対応、`HashKvHashMemoAt`） |

どの仕様も、受け手の Hash が元のままであることも結論に入れた。仕様は tests/programs/hash_ewo_hash_memo_rewrite.rb
（`Specs/HashEwoHashMemoRewrite`）に書いた。CRuby・Spinel・意味論の出力は一致した。
