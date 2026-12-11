# 配列と Range の each_cons・each_slice に引数なしの with_index を重ねた Enumerator の find

docs/decisions/2026-12-11-arr-range-slice-cons-wi0-find.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.ArrRangeSliceConsWi0Find.WiPairAt.upd` | `find` が返す組 `[窓・区切り, i]`（`WiPairAt`）は、書き換えを受けない番地にあれば `HeapUpd` で保たれる |
| **`Specs.ArrRangeSliceConsWi0Find.arr_cons_wi_find_call`** | `a.each_cons(n).with_index.find { \|w, i\| break nil if w[0] > t; w[0] == i }` は nil か、最初に止まる窓の組 `[窓, i]` |
| **`Specs.ArrRangeSliceConsWi0Find.arr_slice_wi_find_call`** | `a.each_slice(n).with_index.find { \|s, i\| break nil if i > t; s[0] == i }` は nil か、組 `[区切り, i]` |
| **`Specs.ArrRangeSliceConsWi0Find.range_cons_wi_find_call`** | `(lo..hi).each_cons(n).with_index.find { \|w, i\| break nil if w[0] > t; i == u }` は nil か、組 `[窓, i]` |
| **`Specs.ArrRangeSliceConsWi0Find.range_slice_wi_find_call`** | `(lo..hi).each_slice(n).with_index.find { \|s, i\| break nil if s[0] > t; i >= u }` は nil か、組 `[区切り, i]` |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/arr_range_slice_cons_wi0_find.rb` を足した。CRuby・Spinel・意味論の出力は一致する。

## 信頼する基盤

変わらない。
