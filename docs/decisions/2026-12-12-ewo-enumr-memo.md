# memo を書き換える each_with_object の Enumerator を広げる（2026-12-12）

## 背景

docs/decisions/2026-12-12-ewo-enumr-break.md では、配列の `each_with_object(memo)` の Enumerator の `any?` で、ブロックが memo の配列に
要素を足してから `break` で抜ける形（`collect_until`）を1つだけ書いた。同じ形を Range・`count`・`find_index`・`find` に広げ、ブロックが
足したばかりの memo を読む形も入れる。

## 決めたこと

意味論も補題も変えていない。仕様だけを足した。どれも `collect_until` と同じく、`%each_pack` の約束（`arr_ewo_pack_stopsE`・
`range_ewo_pack_stopsE`）の書き換えてよい番地 `W` に memo の配列の番地を入れ、繰り返しの不変条件に「`i` 回目までの memo の中身が
先頭 `i` 個」を入れる。

- `count`（`enumr_count_twoTX`）: ブロックが `w << x` のあと `w[0]` を読む。不変条件の memo の中身から、`w[0]` は配列の先頭の要素になる
  （`arrIndex_take_snoc_zero`）
- `find_index`（`enumr_find_index_twoTXB`）: 止まったときの memo の中身も不変条件から決まる
- `find`（`enumr_find_TXB`）: `find` は組 `[x, memo]` の配列を1つの値として受け取り、ブロックの引数 `|x, w|` に分ける。見つけたときに返す
  組の2つ目は memo の配列そのもので、その中身は先頭 `i + 1` 個（`MemoPairAt`）。組の配列は memo より後ろの番地にあるので、ブロックが
  memo を書き換えても組の中身は変わらない（`arrGet_set_ne`）

memo を Hash にする形は、同じキーを2度足すと要素の数が足した回数と合わないので、この段階では入れなかった。

仕様は tests/programs/arr_range_ewo_memo.rb（`Specs/ArrRangeEwoMemo`）に書いた。

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `range_collect_until_call` | `m = []; (lo..up).each_with_object(m).any? { \|x, w\| break nil if x < 0; w << x; x > t }; m.size` | 足した数（`firstStopVal`） |
| `count_over_first_call` | `m = []; xs.each_with_object(m).count { \|x, w\| break -1 if x < 0; w << x; x > w[0] }` | `breakCntVal`（先頭より大きい要素の数、負があれば -1） |
| `range_collect_index_call` | `m = []; (lo..up).each_with_object(m).find_index { \|x, w\| break nil if x > t; w << x; x == u }; m.size` | 足した数（`firstStopVal`） |
| `collect_find_call` | `m = []; xs.each_with_object(m).find { \|x, w\| break nil if x < 0; w << x; x > t }` | nil か、組 `[xs[i], memo]`（memo は先頭 `i + 1` 個） |

CRuby・Spinel・意味論の出力は一致した。
