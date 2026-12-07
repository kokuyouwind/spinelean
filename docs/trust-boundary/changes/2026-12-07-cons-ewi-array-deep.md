# `each_cons` の Enumerator の `each_with_index` と、配列を一番内側にした `reverse_each` の深い重ねの仕様の例

docs/decisions/2026-12-07-cons-ewi-array-deep.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.ConsEwiRaise.cons_ewi_raise_call`** | `n.times.each_cons(k).each_with_index { \|w, i\| raise IndexError if i >= m; t += w[0] }` を `rescue IndexError` で囲んだメソッドは、窓の数 `n + 1 - k` と `m` の小さいほうを `j` として `idxSum j`（`0 + 1 + … + (j - 1)`）を返す（`tests/programs/cons_ewi_raise.rb`） |
| `Specs.ConsEwiRaise.window_head` | 長さ `k`（`0 < k`）の窓 `(l.drop i).take k` の `[0]` は `l[i]` |
| **`Specs.ArrayRevDeep.arr_rev2_slice_raise_call`** | `a.each.reverse_each.reverse_each.each_slice(k) { ... }` で最初の `m` 個の区切りの長さを足して IndexError で抜けるメソッドは `min L (m.toNat * k)` を返す（`L` は配列の長さ。`tests/programs/array_rev_deep.rb`） |
| **`Specs.ArrayRevDeep.arr_rev3_cons_raise_call`** | `a.each.reverse_each.reverse_each.reverse_each.each_cons(2) { ... }` で、逆順の列の隣り合う2つの積を先頭から `min (L - 1) m.toNat` 個足した和 `pairSum zs.reverse _` を返す |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。新しい補題は足さず、すでにある約束（`revChainS_each_cons_stopsE`・
`enumr_cons_enumr_chunkStopsE`・`enumr_each_with_index_stopsE`・`revChainS_each_slice_stopsE`）をつないだ。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/array_rev_deep.rb`（CRuby・Spinel・意味論の出力が一致する）と
`tests/programs/cons_ewi_raise.rb`（CRuby と意味論が一致する。Spinel は `each_cons` の Enumerator に続く `each_with_index` を
コンパイル時に断るので `spinel-refuses` 注釈）を足した。
