# Range の each_slice・each_cons の Enumerator の any?・find を利用者の break で抜ける例（2026-12-11）

## 背景

Range の `each_slice`・`each_cons` の Enumerator の `all?`・`none?` を利用者の `break` で抜ける例は
docs/decisions/2026-12-11-range-slice-cons-all-none-break.md で証明した。次の候補に、同じ形の `any?`・`find` 版を残していた。
`any?` は `all?`・`none?` と同じ `enumr_pred_TXB` で扱える。`find` の一般の補題は `enumr_find_endW`（EndlessTakeLemmas.lean）
だけで、利用者のブロックが `break` で抜ける形を扱えなかった。

## 決めたこと

意味論は変えていない。

- 新しい補題のファイル `lean/SpinelSem/EnumrFindBreakLemmas.lean` に `enumr_find_TXB` を足した。`%each_pack` が `ChunkStopsETX` の形で
  値を渡すときの Enumerator の `find` の一般の仕様で、見つからなければ nil、見つかればその値、利用者のブロックの `break`・例外なら
  メソッドも同じ形で止まる。証明は `enumr_pred_TXB` と `enumr_find_endW` を合わせた形
- 仕様の例 `tests/programs/range_slice_cons_any_find_break.rb` を足した
  - `range_cons_any_eq(lo, hi, n, t, u)`: `(lo..hi).each_cons(n).any? { |w| break w[0] if w[0] > t; w[0] == u }`。
    `range_cons_enumr_chunkStopsE` を `enumr_pred_TXB` に重ねる（`range_cons_any_eq_call`）
  - `range_slice_find_eq(lo, hi, n, t, u)`: `(lo..hi).each_slice(n).find { |s| break nil if s[0] > t; s[0] == u }`。
    `range_slice_enumr_chunkStopsE` を `enumr_find_TXB` に重ねる（`range_slice_find_eq_call`）。見つけた区切りは配列なので、
    値を `Value` の関数で書かず、「nil か、ヒープ上の区切り `sliceAt` の配列への参照か」を場合ごとに述べる
- 区切りの先頭 `sliceHead` と、区切り・窓の先頭を読む補題は Specs/RangeSliceConsAllNoneBreak のものを使った

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- Hash の `each_with_object(k)` の `all?`・`none?` で `k` がもう Hash のキーになっている形（回している途中で値を書き換える）
- `enumr_find_TXB` を Hash や Array の `each_slice`・`each_cons` の Enumerator の `find` に当てはめる
