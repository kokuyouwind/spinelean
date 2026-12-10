# Range の each_slice・each_cons の Enumerator の all?・none? を利用者の break で抜ける例

docs/decisions/2026-12-11-range-slice-cons-all-none-break.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.RangeSliceConsAllNoneBreak.arrIndex_sliceAt_range_zero` | Range `lo..hi` を `K` 個ずつに区切った `i` 番目の区切りの先頭は `lo + i * K` |
| `Specs.RangeSliceConsAllNoneBreak.arrIndex_window_range_zero` | Range `lo..hi` の `i` 番目からの長さ `K` の窓の先頭は `lo + i` |
| **`Specs.RangeSliceConsAllNoneBreak.range_slice_all_ne_call`** | `(lo..hi).each_slice(n).all? { \|s\| break s[0] if s[0] > t; s[0] != u }` は、先頭が `t` より大きい区切りにも `u` と等しい区切りにも出会わなければ true、先に `t` より大きければその先頭、先に `u` と等しければ false（`sliceAllNeVal`）。出力は変えない |
| **`Specs.RangeSliceConsAllNoneBreak.range_cons_none_eq_call`** | `(lo..hi).each_cons(n).none? { \|w\| break nil if w[0] > t; w[0] == u }` は、先頭が `t` より大きい窓にも `u` と等しい窓にも出会わなければ true、先に `t` より大きければ nil、先に `u` と等しければ false（`consNoneEqVal`） |

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/range_slice_cons_all_none_break.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
