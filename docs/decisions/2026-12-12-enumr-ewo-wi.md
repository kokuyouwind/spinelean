# Enumerator に重ねた each_with_object に with_index を重ね、分解の引数で受ける（2026-12-12）

## 背景

docs/decisions/2026-12-12-enumr-ewo-memo.md では、`each_slice(k)`・`each_cons(k)` の Enumerator に重ねた `each_with_object(memo)` の
Enumerator の約束（`EwoEnumrLemmas`）を足し、ブロック `|s, w|` で memo を書き換える仕様を書いた。そこでは、さらに `with_index` を
重ねた形（`xs.each_slice(k).each_with_object(m).with_index(1)`）の仕様の例を書かなかった。この形のブロックは引数を `|(s, w), i|` と
分けて受けるのが自然で、分けて受ける引数の仕様の例がまだなかったためである。

分解の引数 `|(s, w), i|` は、harness/ast.rb がその位置の引数を名前 `%d0` で受け取り、本体の前に多重代入 `s, w = %d0` を置く形に
読み替える（docs/decisions/2026-12-02-zip-minmax.md、信頼する基盤）。

## 決めたこと

意味論は変えていない。新しい補題のファイルも足していない。

- 約束は既存の補題を重ねるだけで出る: `arr_slice_ewo_chunkStopsE` などの `each_with_object` の Enumerator の約束に、`wi_chunkStopsE`
  （`with_index(off)`・`each_with_index` の Enumerator）を重ねる。`%each_pack` の `i` 番目の値は組 `[[区切り・窓, memo], off + i]`
  （`wiR (ewoRF …) off lo`）
- 分解の引数は、`yield` で `%d0` に組 `[区切り・窓, memo]` を受け取ったあと、多重代入を既存の `masgnM_vars_arr`（右辺が配列1つ）で
  進める。代入のあとの環境は `("w", memo) :: ("s", 区切り) :: ("i", 番号) :: ("%d0", 組) :: 外の環境` になる
- 重ねる段が1つ増えるので、仕様のメソッド表の段を `kk + 10` にした（段階246 は `kk + 8`）

仕様は tests/programs/arr_range_slice_cons_ewo_wi.rb（`Specs/ArrRangeSliceConsEwoWi`）に書いた。

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `slice_wi_collect_call` | `m = []; xs.each_slice(k).each_with_object(m).with_index(1).any? { \|(s, w), i\| break nil if s[0] < 0; w << s[0]; s[0] > t + i }; m.size` | 足した数（`firstStopVal`） |
| `cons_ewi_count_up_call` | `m = []; xs.each_cons(2).each_with_object(m).each_with_index.count { \|(s, w), i\| break -1 if s[0] < 0; w << s[0]; s[1] > w[i] }` | `breakCntVal`（2つ目が1つ目より大きい窓の数、先頭が負の窓があれば -1） |
| `range_slice_wio_index_call` | `m = []; (lo..up).each_slice(k).each_with_object(m).with_index(o).find_index { \|(s, w), i\| break nil if s[0] > t; w << i; s[0] == u }; m.size` | 足した数（`firstStopVal`） |
| `range_cons_wi_find_call` | `m = []; (lo..up).each_cons(2).each_with_object(m).with_index(1).find { \|(s, w), i\| break nil if s[0] < 0; w << s[1]; s[1] > t }` | nil か、組 `[[窓, memo], 1 + i]`（`WiWinMemoAt`） |

CRuby・Spinel・意味論の出力は一致した。
