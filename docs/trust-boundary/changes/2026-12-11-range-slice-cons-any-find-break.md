# Range の each_slice・each_cons の Enumerator の any?・find を利用者の break で抜ける例

docs/decisions/2026-12-11-range-slice-cons-any-find-break.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_find_TXB`** | `%each_pack` が `ChunkStopsETX` の形で値を渡す Enumerator の `find { ... }` は、見つからなければ nil、ブロックの値が truthy になった値を返す。利用者のブロックが `break` や例外で抜ければ、メソッドも同じ形で止まる |
| **`Specs.RangeSliceConsAnyFindBreak.range_cons_any_eq_call`** | `(lo..hi).each_cons(n).any? { \|w\| break w[0] if w[0] > t; w[0] == u }` は、先頭が `t` より大きい窓にも `u` と等しい窓にも出会わなければ false、先に `t` より大きければその先頭、先に `u` と等しければ true（`consAnyEqVal`）。出力は変えない |
| **`Specs.RangeSliceConsAnyFindBreak.range_slice_find_eq_call`** | `(lo..hi).each_slice(n).find { \|s\| break nil if s[0] > t; s[0] == u }` は、止まる区切りがないか先に先頭が `t` より大きい区切りに出会えば nil、先に先頭が `u` と等しい `i` 番目の区切りに出会えば中身が `sliceAt (rangeVals lo hi false) n i` の配列への参照。出力は変えない |

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/range_slice_cons_any_find_break.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
