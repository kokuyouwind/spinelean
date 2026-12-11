# Range の each_slice・each_cons と、each_with_index・with_index の Enumerator の find_index を利用者の break で抜ける例（2026-12-11）

## 背景

docs/decisions/2026-12-11-arr-hash-slice-cons-count-index-break.md で、値を1つ渡す Enumerator の `find_index` の一般の仕様
`enumr_find_index_TXB` を足し、配列の `each_cons` の `find_index` を `break` で抜ける例を証明した。次の候補に、Range の
`each_slice`・`each_cons` と、値を2つ渡す `each_with_index`・`with_index` の Enumerator に広げることを残していた。

## 決めたこと

意味論は変えていない。

- 新しい補題 `enumr_find_index_twoTXB`（`lean/SpinelSem/EnumrTwoFindIndexBreakLemmas.lean`）: 値を2つ渡す Enumerator（`ValsTwo`）の
  `find_index { ... }` の一般の仕様。`%each_pack` がまとめた2要素の配列を分けて `yield(x0, x1)` でブロックに渡す。ほかは
  `enumr_find_index_TXB` と同じ（`enumr_count_twoTX` と `enumr_count_TX` の違いと同じ書き換え）
- 仕様の例 `tests/programs/range_ewi_find_index_break.rb` を足した
  - `range_cons_index_eq(lo, hi, n, t, u)`: `(lo..hi).each_cons(n).find_index { |w| break w[0] if w[0] > t; w[0] == u }`
    （`range_cons_enumr_chunkStopsE` を `enumr_find_index_TXB` に重ねる。`range_cons_index_eq_call`）
  - `range_slice_index_eq(lo, hi, n, t, u)`: `(lo..hi).each_slice(n).find_index { |s| break nil if s[0] > t; s[0] == u }`
    （`range_slice_enumr_chunkStopsE` を `enumr_find_index_TXB` に重ねる。`range_slice_index_eq_call`）
  - `ewi_index_at_least(xs, t)`: `xs.each_with_index.find_index { |x, i| break x if x < 0; x >= t }`
    （`arr_ewi_pack_stopsE` を `enumr_find_index_twoTXB` に重ねる。`ewi_index_at_least_call`）
  - `range_wi_index_eq(lo, hi, t, u)`: `(lo..hi).each.with_index(1).find_index { |x, i| break nil if i > t; x == u }`
    （`range_wi_chunkStopsE` を `enumr_find_index_twoTXB` に重ねる。`range_wi_index_eq_call`）
- 値は「最初に止まる位置の値」（`firstStopVal`）で書く

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- Hash の `each_with_object(k)` の `all?`・`none?` で `k` がもう Hash のキーになっている形（回している途中で値を書き換える）
- `enumr_find_index_twoTXB` を Hash の `each_with_index`・`each_with_object` の Enumerator（回しているあいだヒープを書き換える形）に当てはめる
