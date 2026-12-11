# Range の each_cons・each_slice に with_index(off)・each_with_index を重ねた Enumerator の find_index（2026-12-11）

## 背景

docs/decisions/2026-12-11-arr-range-slice-cons-wi-off-find.md で、配列・Range の `each_cons(n)`・`each_slice(n)` に `with_index(off)` を
重ねた Enumerator の `find` と、配列の `each_slice(n).with_index(off)` の `find_index` を示した。Range の窓・区切りに `with_index(off)`・
`each_with_index` を重ねた `find_index` が残っていた。

## 決めたこと

意味論は変えていない。新しい補題のファイルも足していない。

- ブロックが `break nil if brk; hit` の形の `find_index` の値を、仕様のファイルの `breakIdxVal S brk hit` 1つで書く。先頭から見て
  `brk` か `hit` が真になる最初の位置 `j` がなければ nil、`brk j` が真なら nil、そうでなければ `j`。場合ごとの等式
  `breakIdxVal_none`・`breakIdxVal_hit`・`breakIdxVal_brk` を足し、4つの仕様はどれもこの3つで値を決める
  （前の段階では止まる条件と値を仕様ごとに `sliceIdxStopO`・`sliceIdxValO` のように定義していた）
- 証明は `Specs.ArrRangeSliceConsWiOffFind` の `arr_slice_wio_index_call`（`enumr_find_index_twoTXB`）と
  `range_cons_wio_find_call`・`range_slice_wio_find_call`（Range の窓・区切りの `%each_pack`）を合わせて写した。
  `each_with_index` は `each_with_index_enumr` と `off := 0`

仕様の例 `tests/programs/range_slice_cons_wi_off_index.rb`（`Specs.RangeSliceConsWiOffIndex`）。どれもブロックは利用者の `break` で抜けてよい:

- `range_cons_wio_index(lo, hi, n, o, t, u)`: `(lo..hi).each_cons(n).with_index(o).find_index { |w, i| break nil if w[0] > t; i >= u }`
- `range_slice_wio_index(lo, hi, n, o, t, u)`: `(lo..hi).each_slice(n).with_index(o).find_index { |s, i| break nil if i > t; s[0] >= u }`
- `range_cons_ewi_index(lo, hi, n, t, u)`: `(lo..hi).each_cons(n).each_with_index.find_index { |w, i| break nil if i > t; w[0] == u }`
- `range_slice_ewi_index(lo, hi, n, t, u)`: `(lo..hi).each_slice(n).each_with_index.find_index { |s, i| break nil if s[0] > t; i == u }`

## Spinel との差

なし。CRuby・Spinel・意味論の出力は一致した。

## 次の候補

- 配列の `each_cons`・`each_slice` に `each_with_index` を重ねた `find_index`、`with_index(off)` の `count`・`none?` の残り
- `breakIdxVal` を前の段階の `sliceIdxValO` などに当てはめて、仕様ごとの定義を減らす
