# 一番内側を配列・Range にした `each_slice`・`each_cons` の `with_index(o).reverse_each`（2026-12-08）

## 背景

`n.times.each_slice(k).with_index(1).reverse_each { ... }` と `each_cons` の版は、break・例外込みで証明した
（docs/decisions/2026-12-08-slice-wi-rev-each.md）。そこで使った `revChainS_slice_wi_reverse_each_stopsE`・
`revChainS_cons_wi_reverse_each_stopsE` は、一番内側の Enumerator を `RevChainS` の `RevSrc`（`n.times`・Range の `each`・配列の `each`）で
受けるので、配列と Range の形もそのまま書けるはずだった。そこで挙げた次の候補が、それを仕様の例で確かめることだった。

## 決めたこと

意味論も補題も変えず、仕様の例だけを足した。

- `tests/programs/slice_wi_rev_src.rb` と `Specs/SliceWiRevSrc.lean`
- `arr_slice_wi_rev_call`: 配列 `ys` について `xs.each.each_slice(k).with_index(1).reverse_each { |s, i| raise IndexError if i < m; t += s.length }`
  を `rescue IndexError` で囲んだメソッドは `L - min L ((m - 1).toNat * k)`（`L` は要素の数）を返す。要素は何でもよい（`RevChainS` の `.arr`）
- `range_cons_wi_rev_call`: `(lo..up).each.each_cons(k).with_index(1).reverse_each { |w, i| break if i < m; t += w.length }` は
  `k * min S (S + 1 - m).toNat`（`S = L + 1 - k`、`L` は Range の要素の数）を返す（`RevChainS` の `.range`）

証明は `n.times` 版（`Specs/SliceWiRevEach.lean`）の写しで、違うのは一番内側の Enumerator を作る補題（`arr_each_enumr`・`range_each_enumr`）と
`RevChainS` の組み立てだけ。

`xs.each_slice(k)` と直接書くと、受け手が Enumerator でなく配列になるので、`revChainS_*` の形に入らない。例では `xs.each` をはさんだ。

## Spinel との差

固定した版の Spinel は、`Enumerator` の `with_index` に続く `reverse_each` をコンパイル時に断る（これまでと同じ）。
`tests/programs/slice_wi_rev_src.rb` に `# spinel-refuses:` の印をつけた。CRuby と意味論は一致する。

## 次の候補

- `each_with_index.reject` の版
- 直接 `xs.each_slice(k).with_index(1).reverse_each`（配列の `each_slice` の Enumerator を一番内側にする `RevSrc` の拡張）
