# 一番内側を配列・Range にした `each_slice`・`each_cons` の `with_index(o).reverse_each`

docs/decisions/2026-12-08-slice-wi-rev-src.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.SliceWiRevSrc.arr_slice_wi_rev_call`** | 配列 `ys` の `xs.each.each_slice(k).with_index(1).reverse_each { \|s, i\| raise IndexError if i < m; t += s.length }` を `rescue` で囲んだメソッドは `L - min L ((m - 1).toNat * k)` を返し、出力を変えない |
| **`Specs.SliceWiRevSrc.range_cons_wi_rev_call`** | `(lo..up).each.each_cons(k).with_index(1).reverse_each { \|w, i\| break if i < m; t += w.length }` のメソッドは `k * min S (S + 1 - m).toNat`（`S = L + 1 - k`）を返し、出力を変えない |

新しい補題はない（`revChainS_slice_wi_reverse_each_stopsE`・`revChainS_cons_wi_reverse_each_stopsE` の当てはめ）。

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/slice_wi_rev_src.rb` を足した（CRuby と意味論の出力が一致する。
Spinel はコンパイル時に断る）。

## 信頼する基盤

変えていない。
