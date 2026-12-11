# 配列と Hash の each_slice・each_cons の Enumerator の find_index・count と、Hash の each_slice の any? を利用者の break で抜ける例（2026-12-11）

## 背景

docs/decisions/2026-12-11-arr-hash-slice-cons-all-none-break.md で、配列・Hash の `each_slice`・`each_cons` の `all?`・`none?` を
利用者の `break` で抜ける例を足した。次の候補に、Hash の `each_slice` の `any?` と、値を返すほかのメソッド（`count`・`find_index`）を
`break` で抜ける形を残していた。`count` は `enumr_count_TX` がもともと `break`・例外で抜けるブロックを扱えるが、Enumerator の
`find_index` の一般の仕様はまだなかった。

## 決めたこと

意味論は変えていない。

- 新しい補題 `enumr_find_index_TXB`（`lean/SpinelSem/EnumrFindIndexBreakLemmas.lean`）: 値を1つ渡す Enumerator の `find_index { ... }`
  の一般の仕様。`%each_pack` が `ChunkStopsETX` の形で値を渡すとき、`count` と同じく添字を数え、`find` と同じくブロックの値が truthy に
  なったところで止まる。ブロックが `break`・例外で抜ければメソッドも同じ形で止まる。添字が `n` までの整数がモードに収まることを前提にする
- 仕様の例 `tests/programs/arr_hash_slice_cons_count_index_break.rb` を足した
  - `arr_cons_index_eq(a, n, t, u)`: `a.each_cons(n).find_index { |w| break w[0] if w[0] > t; w[0] == u }`
    （`arr_cons_enumr_chunkStopsE` を `enumr_find_index_TXB` に重ねる。`arr_cons_index_eq_call`）
  - `arr_slice_count_lt(a, n, t, u)`: `a.each_slice(n).count { |s| break s[0] if s[0] > t; s[0] < u }`
    （`arr_slice_enumr_chunkStopsE` を `enumr_count_TX` に重ねる。`arr_slice_count_lt_call`）
  - `hash_slice_any_break_add(h, n, u)`: `r = h.each_slice(n).any? { |s| break nil if s[0][1] < 0; s[0][1] == u }` のあと `h[u] = 0`
    （`hash_slice_enumr_chunkStopsETX`（`B` を真にする）を `enumr_pred_TXB`（`b0 := false`）に重ねる。`hash_slice_any_break_add_call`）
  - `hash_cons_count_break_add(h, n, k)`: `r = h.each_cons(n).count { |w| break nil if w[0][1] < 0; w[0][1] > k }` のあと `h[k] = 0`
    （`hash_cons_enumr_chunkStopsETX`（`B` を真にする）を `enumr_count_TX` に重ねる。`hash_cons_count_break_add_call`）
- 値は「最初に止まる位置の値」（`firstStopVal`）で書く。数える値は位置のうち条件を満たすものの数 `cntPos`

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- Hash の `each_with_object(k)` の `all?`・`none?` で `k` がもう Hash のキーになっている形（回している途中で値を書き換える）
- `enumr_find_index_TXB` を Range の `each_slice`・`each_cons` や `each_with_index` の Enumerator（値を2つ渡す形）に広げる
