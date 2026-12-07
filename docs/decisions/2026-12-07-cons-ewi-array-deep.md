# `each_cons` の Enumerator の `each_with_index` と、配列を一番内側にした `reverse_each` の深い重ねの仕様の例（2026-12-07）

## 背景

docs/decisions/2026-12-07-rev-deep-slice.md で、`reverse_each` を何段重ねた Enumerator でも `each_slice`・`each_cons` を例外で
抜けてよい形で扱えるようにし（`revChainS_each_slice_stopsE`・`revChainS_each_cons_stopsE`）、`each_slice` の Enumerator の
`each_with_index` の仕様の例を足した。次の候補として、`each_cons` の Enumerator の `each_with_index` と、一番内側が配列のときの
深い重ねの仕様の例が残っていた。

## 決めたこと

両方を仕様の例として足した。新しい補題は要らず、すでにある約束をつなぐだけで書けた。

- `each_cons` の Enumerator の `each_with_index` は、`revChainS_each_cons_stopsE`（`m = 0`）を `enumr_cons_enumr_chunkStopsE` で
  Enumerator にし、`enumr_each_with_index_stopsE` に渡す。`each_slice` のときと同じ形
- 一番内側が配列の重ねは、`arr_each_enumr`・`enumr_reverse_each_enumr` で作った Enumerator から `RevChainS`（`.arr p`）を組み立て、
  `revChainS_each_slice_stopsE`（2段）・`revChainS_each_cons_stopsE`（3段）に渡す。もとの配列 `a` の番地は `RevChainS` が
  Enumerator より前にあることを言い、`reverse_each` の段が値を集める配列・`each_slice` と `each_cons` が作る配列とは重ならない。
  3段重ねると `a` の要素を逆順に回すので、仕様は `zs.reverse` で書く

意味論は変えていない。

## 仕様

- `tests/programs/cons_ewi_raise.rb`・`Specs/ConsEwiRaise.lean`
  - `cons_ewi_raise(n, k, m)`: `n.times.each_cons(k).each_with_index { |w, i| raise IndexError if i >= m; t += w[0] }`。
    窓の数 `n + 1 - k` と `m` の小さいほうを `j` として `0 + 1 + … + (j - 1)`（`idxSum`）
- `tests/programs/array_rev_deep.rb`・`Specs/ArrayRevDeep.lean`
  - `arr_rev2_slice_raise(a, k, m)`: `a.each.reverse_each.reverse_each.each_slice(k) { |s| raise IndexError if c >= m; t += s.length; c += 1 }`。
    `min L (m.toNat * k)`（`L` は `a` の長さ。要素はどの値でもよい）
  - `arr_rev3_cons_raise(a, m)`: `a.each.reverse_each.reverse_each.reverse_each.each_cons(2) { |w| raise IndexError if c >= m; t += w[0] * w[1]; c += 1 }`。
    逆順の列の隣り合う2つの積を、先頭から `min (L - 1) m.toNat` 個足した和（`pairSum`）

## Spinel との差

`tests/programs/array_rev_deep.rb` は CRuby・Spinel・意味論で一致する。`tests/programs/cons_ewi_raise.rb` は、Spinel が
`each_cons` の Enumerator に続く `each_with_index` をコンパイル時に断る（`unsupported call ... each_with_index`）ので
`spinel-refuses` 注釈をつけた。`each_slice` のときと同じ種類の制限で、バグ報告の下書きは足さない。
