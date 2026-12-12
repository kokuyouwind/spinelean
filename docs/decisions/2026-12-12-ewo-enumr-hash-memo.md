# memo が Hash の each_with_object の Enumerator（2026-12-12）

## 背景

docs/decisions/2026-12-12-ewo-enumr-memo.md では、`each_with_object(memo)` の Enumerator のブロックが memo の配列に `w << x` で
要素を足す形を書いた。memo を Hash にする形は、同じキーを2度足すと組の数が足した回数と合わないので見送っていた。

## 決めたこと

意味論も補題のファイルも変えていない。仕様だけを足した。キーがどれも違う形（Range の値か、その時点の memo の組の数 `w.size`）に
限れば、`w[k] = v`（`hash_set`）の `hashInsert` は毎回末尾に足すだけになる。そこで memo の Hash の組を「`i` 回目までに足した組を
足した順に並べた列」（`memoPairs f w i`）で言い、`memoPairs_succ`（キー `f i` が前のどのキーとも違えば `hashInsert` は
`memoPairs f w (i + 1)`）で1段ずつ進める。

`%each_pack` の約束と受け側は配列の memo の形と同じ（`arr_ewo_pack_stopsE`・`range_ewo_pack_stopsE` の書き換えてよい番地 `W` に memo の
Hash の番地を入れる）。memo の Hash は回している Hash ではないので組の数は 0 のままで、`h[k] = v` も `size` も途中で使える。

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `range_mark_until_call` | `m = {}; (lo..up).each_with_object(m).any? { \|x, w\| break nil if x < 0; w[x] = true; x > t }; m.size` | 足した数（`firstStopVal`） |
| `count_over_first_h_call` | `m = {}; xs.each_with_object(m).count { \|x, w\| break -1 if x < 0; w[w.size] = x; x > w[0] }` | `breakCntVal`（先頭より大きい要素の数、負があれば -1） |
| `range_mark_index_call` | `m = {}; (lo..up).each_with_object(m).find_index { \|x, w\| break nil if x > t; w[x] = x; x == u }; m.size` | 足した数（`firstStopVal`） |
| `collect_find_h_call` | `m = {}; xs.each_with_object(m).find { \|x, w\| break nil if x < 0; w[w.size] = x; x > t }` | nil か、組 `[xs[i], memo]`（memo は番号 `j ≤ i` から `xs[j]` への対応、`HashMemoPairAt`） |

仕様は tests/programs/range_arr_ewo_hash_memo.rb（`Specs/RangeArrEwoHashMemo`）に書いた。CRuby・Spinel・意味論の出力は一致した。

同じキーを2度足す形（`w[x % 3] = x` など）は、組の列を `hashInsert` を重ねた形のまま言えば書けるが、仕様が読みにくくなるので次に回す。
