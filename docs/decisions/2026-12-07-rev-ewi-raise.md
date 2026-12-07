# `reverse_each` の重ねを例外で抜けてよい形に広げ、`each_with_index` の例外の仕様を書く（2026-12-07）

## 背景

`reverse_each` を `m` 段重ねた Enumerator の `%each_pack` の約束 `revChainS_chunkStopsL` と、その `each_with_index` の仕様
`revChainS_each_with_index_stopsW` は、ブロックが `break` だけで抜ける形（`ChunkStopsW`）だった
（docs/decisions/2026-12-07-ewi-stops.md）。ブロックの中で `raise` して外の `rescue` に来るメソッドの仕様は書けなかった。
また、包まない `n.times`・Range の `each` の Enumerator を `each_with_index` で回し、例外で抜けるメソッドの仕様もなかった。

## 決めたこと

- `reverse_each` の一般形 `enumr_reverse_each_stopsG` を、利用者のブロックが例外で抜けてよい形 `enumr_reverse_each_stopsGE`
  （約束は `ChunkStopsE`）に広げ、元の主張はその系にした。中の `%each_pack` に渡すのは値を集めるだけのブロックなので、中の約束は
  `ChunkStopsW` のままでよい
- 受け渡しの段の `ChunkStopsE` 版に、ヒープについての前提 `Ph` を中へ渡す形 `chunkStopsE_fwdH`・`chunkStopsE_layerH` を足し、
  前提のない `chunkStopsE_fwd`・`chunkStopsE_layer` はその系にした（`ChunkStopsW` の `chunkStopsW_fwdH`・`chunkStopsW_layerH` と同じ形）
- 一番内側の Enumerator の約束 `revSrc_chunkStopsE` と、重ねた Enumerator の約束 `revChainS_chunkStopsE` を足し、
  `revSrc_packStopsW`・`revChainS_chunkStopsL` はその系にした
- `each_with_index` の段: `revChainS_each_with_index_stopsE`（重ねた形）と `revSrc_each_with_index_stopsE`（包まない形）を足し、
  `revChainS_each_with_index_stopsW` はその系にした

2つの案（重ねを例外で抜けてよい形にする・Range や `n.times` の Enumerator の `each_with_index` の仕様）は、どちらも
`revSrc_chunkStopsE` から出るので、両方入れた。

意味論は変えていない。

## 仕様

- `tests/programs/rev_ewi_raise.rb`・`Specs/RevEwiRaise.lean`
  - `rev_ewi_raise(lo, hi, m)`: `(lo..hi).each.reverse_each.each_with_index { |x, i| raise IndexError if i >= m; t += x * i }` を
    `rescue IndexError` で囲む。後ろから `min L m.toNat` 個の要素に添字を掛けた和
  - `times_ewi_raise(n, m)`: `n.times.each_with_index { ... }` の同じ形。`Σ_{i < min n m} i * i`

## Spinel との差

`tests/programs/rev_ewi_raise.rb` は CRuby・Spinel・意味論で一致する。
