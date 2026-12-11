# 配列と Range の each_cons・each_slice に with_index(off)・each_with_index を重ねた Enumerator

docs/decisions/2026-12-11-arr-range-slice-cons-wi-off.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.ArrRangeSliceConsWiOff.arr_cons_wio_any_call`** | `a.each_cons(n).with_index(o).any? { \|w, i\| break w[0] if w[0] > t; w[0] == i }` は、窓の先頭が `t` より大きいか `o + i` と等しい最初の窓で決まる値（`consAnyVal`） |
| **`Specs.ArrRangeSliceConsWiOff.arr_slice_ewi_find_call`** | `a.each_slice(n).each_with_index.find { \|s, i\| break nil if i > t; s[0] == i }` は nil か、組 `[区切り, i]` |
| **`Specs.ArrRangeSliceConsWiOff.range_cons_ewi_all_call`** | `(lo..hi).each_cons(n).each_with_index.all? { \|w, i\| break i if w[0] > t; i != u }` の値（`consAllVal`） |
| **`Specs.ArrRangeSliceConsWiOff.range_slice_wio_count_call`** | `(lo..hi).each_slice(n).with_index(o).count { \|s, i\| break s[0] if s[0] > t; i < u }` は、`o + i < u` の区切りの数か、最初に先頭が `t` より大きい区切りの先頭（`sliceCntVal`） |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/arr_range_slice_cons_wi_off.rb` を足した。CRuby・Spinel・意味論の出力は一致する。

## 信頼する基盤

変わらない。
