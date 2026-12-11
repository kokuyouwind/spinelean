# 配列と Range の each_cons・each_slice に with_index(off) を重ねた Enumerator の find と find_index

docs/decisions/2026-12-11-arr-range-slice-cons-wi-off-find.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.ArrRangeSliceConsWiOffFind.arr_cons_wio_find_call`** | `a.each_cons(n).with_index(o).find { \|w, i\| break nil if w[0] > t; w[0] == i }` は nil か、組 `[窓, o + i]`（`WiPairAtO`） |
| **`Specs.ArrRangeSliceConsWiOffFind.arr_slice_wio_index_call`** | `a.each_slice(n).with_index(o).find_index { \|s, i\| break nil if i > t; s[0] == i }` は、番号 `o + j` が `t` より大きいか先頭と等しい最初の区切りで決まる値（`sliceIdxValO`。返すのは位置 `j`） |
| **`Specs.ArrRangeSliceConsWiOffFind.range_cons_wio_find_call`** | `(lo..hi).each_cons(n).with_index(o).find { \|w, i\| break nil if w[0] > t; i == u }` は nil か、組 `[窓, o + i]` |
| **`Specs.ArrRangeSliceConsWiOffFind.range_slice_wio_find_call`** | `(lo..hi).each_slice(n).with_index(o).find { \|s, i\| break nil if s[0] > t; i >= u }` は nil か、組 `[区切り, o + i]` |
| `Specs.ArrRangeSliceConsWiOffFind.WiPairAtO.upd`・`wiPairAtO_zero` | 番号を整数にした組の述語がヒープの書き換えで保たれること、番号 `0 + i` なら `WiPairAt` と同じこと |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/arr_range_slice_cons_wi_off_find.rb` を足した。CRuby・Spinel・意味論の出力は一致する。

## 信頼する基盤

変わらない。
