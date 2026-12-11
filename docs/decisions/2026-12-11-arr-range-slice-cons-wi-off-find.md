# 配列と Range の each_cons・each_slice に with_index(off) を重ねた Enumerator の find と find_index（2026-12-11）

## 背景

docs/decisions/2026-12-11-arr-range-slice-cons-wi-off.md で、配列・Range の `each_cons(n)`・`each_slice(n)` に `with_index(off)`・
`each_with_index` を重ねた Enumerator の `any?`・`all?`・`count` と、番号が 0 から始まる `each_with_index` の `find` を示した。
番号を `off` から数える `with_index(off)` の `find`（返す組の番号が `off + i`）と `find_index` が残っていた。

## 決めたこと

意味論は変えていない。新しい補題のファイルも足していない。

- 返す組を言う述語 `WiPairAtO H r m xs`（番号 `m` は整数）を仕様のファイルに足した。`WiPairAt`（番号は 0 から数えた自然数）は
  そのまま残し、`wiPairAtO_zero` で `WiPairAtO H r (0 + i) xs ↔ WiPairAt H r i xs` を示した
- `find_index` が返すのは 0 から数えた位置 `i` で、ブロックが見る番号 `off + i` ではない。仕様の値 `sliceIdxValO` もそう書き、前提に
  「位置（要素の数まで）の整数がモードに収まること」と「`off` に要素の数までを足した整数がモードに収まること」の両方を置く
- 証明は引数なしの `with_index` の証明（`Specs.ArrRangeSliceConsWi0Find`・`Specs.ArrRangeSliceConsWi0`）を、`with_index_enumr` の
  `off := o`、環境の `o`、止まる条件の `o + i` に置き換えて写した

仕様の例 `tests/programs/arr_range_slice_cons_wi_off_find.rb`（`Specs.ArrRangeSliceConsWiOffFind`）。どれもブロックは利用者の `break` で抜けてよい:

- `arr_cons_wio_find(a, n, o, t)`: `a.each_cons(n).with_index(o).find { |w, i| break nil if w[0] > t; w[0] == i }`
- `arr_slice_wio_index(a, n, o, t)`: `a.each_slice(n).with_index(o).find_index { |s, i| break nil if i > t; s[0] == i }`
- `range_cons_wio_find(lo, hi, n, o, t, u)`: `(lo..hi).each_cons(n).with_index(o).find { |w, i| break nil if w[0] > t; i == u }`
- `range_slice_wio_find(lo, hi, n, o, t, u)`: `(lo..hi).each_slice(n).with_index(o).find { |s, i| break nil if s[0] > t; i >= u }`

## Spinel との差

なし。CRuby・Spinel・意味論の出力は一致した。

## 次の候補

- `readPairs`（docs/decisions/2026-12-11-pair-read.md）を書き換えのない Hash の `find`（`ArrHashSliceConsFindBreak` など）に当てはめる
- Range の `each_cons`・`each_slice` に `with_index(off)`・`each_with_index` を重ねた `find_index`
