# 配列・Range の each_cons・each_slice に with_index(off)・each_with_index を重ねた Enumerator の count・none?（2026-12-11）

## 背景

docs/decisions/2026-12-11-arr-slice-cons-ewi-index.md までで、配列・Range の窓（`each_cons`）・区切り（`each_slice`）に `with_index(off)`・
`each_with_index` を重ねた Enumerator の `any?`・`all?`・`find`・`find_index` を示した。`count` は Range の区切りに `with_index(off)` を
重ねた形だけで、`none?` は番号を重ねた形をまだ1つも示していなかった。

## 決めたこと

意味論は変えていない。新しい補題のファイルも足していない。`count` は `enumr_count_twoTX`、`none?` は `enumr_pred_twoTXB`
（`b0 := true`・`stopT := true`・`builtinEnumTarget_enumrNone`）に、既存の `arr_cons_wi_chunkStopsE`・`arr_slice_wi_chunkStopsE`・
`range_cons_wi_chunkStopsE` を重ねる。証明は `Specs.ArrRangeSliceConsWiOff` の `range_slice_wio_count_call`・`arr_cons_wio_any_call`・
`range_cons_ewi_all_call` を写した。値は既存と同じく `firstStopVal` で書いた。

仕様の例 `tests/programs/arr_range_slice_cons_wi_count_none.rb`（`Specs.ArrRangeSliceConsWiCountNone`）。どれもブロックは利用者の `break` で抜けてよい:

- `arr_cons_wio_count(a, n, o, t, u)`: `a.each_cons(n).with_index(o).count { |w, i| break w[0] if w[0] > t; i < u }`
- `arr_slice_ewi_none(a, n, t, u)`: `a.each_slice(n).each_with_index.none? { |s, i| break i if s[0] > t; i == u }`
- `range_cons_wio_none(lo, hi, n, o, t, u)`: `(lo..hi).each_cons(n).with_index(o).none? { |w, i| break w[0] if w[0] > t; i == u }`
- `range_cons_ewi_count(lo, hi, n, t, u)`: `(lo..hi).each_cons(n).each_with_index.count { |w, i| break i if w[0] > t; w[0] < u }`

## Spinel との差

なし。CRuby・Spinel・意味論の出力は一致した。
