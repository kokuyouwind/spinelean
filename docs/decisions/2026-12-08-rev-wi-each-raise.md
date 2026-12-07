# `reverse_each` の重ねの `with_index(o)` の Enumerator の `each` を例外で抜ける形（2026-12-08）

## 背景

`reverse_each` で包んだ Enumerator のブロックつき `with_index(o) { ... }` は、例外で抜けてよい形
（`revChainS_with_index_stopsE`。docs/decisions/2026-12-07-rev-wi-raise.md）で書けるようになった。ブロックなしの `with_index(o)` が
作る Enumerator を `each { ... }` で回す形は、一番内側が Range か配列の `each` のとき（`range_wi_each_stopsE`・`arr_wi_each_stopsE`）
しかなかった。

## 決めたこと

`RevWiStopsLemmas.lean` に2つの補題を足した。`enumr_wi_each_stopsE`（元の Enumerator の `%each_pack` が `ChunkStopsE` なら
`with_index(o)` の Enumerator の `each` も同じ約束で値と添字 `o + i` を渡す）に、`revSrc_chunkStopsE`・`revChainS_chunkStopsE` を
重ねるだけである。

- `revSrc_wi_each_stopsE`: 包まない一番内側（`n.times`・Range・配列の `each`）の Enumerator の `with_index(o).each { ... }`
- `revChainS_wi_each_stopsE`: 一番内側を `reverse_each` で `m` 段包んだ Enumerator の `with_index(o).each { ... }` は、
  `revIter m ys` の `i` 番目と添字 `o + i` をブロックに渡す

意味論は変えていない。

## 仕様（`tests/programs/rev_wi_each_raise.rb`・`Specs/RevWiEachRaise.lean`）

- `rev_weach(n, m)`: `n.times.reverse_each.with_index(1).each { |x, i| raise IndexError if i > m; t += x * i }` を
  `rescue IndexError` で囲む。返す値は `rsumTo n.toNat (min n.toNat m.toNat)`（`rev_wraise` と同じ値）
- `range_rev_weach(lo, hi, m)`: 一番内側を `(lo..hi).each` にした同じ形。返す値は `rrsumTo lo L (min L m.toNat)`
  （`L` は Range の長さ）

## Spinel との差

`tests/programs/rev_wi_each_raise.rb` は CRuby・Spinel・意味論で一致する。

## 次の候補

- Range の `each_with_index` の Enumerator（ブロックなしの `(lo..hi).each_with_index`）を使う仕様の例
- `with_index(o)` の Enumerator を `reverse_each` で包む向き（`xs.each.with_index(1).reverse_each`）の仕様
