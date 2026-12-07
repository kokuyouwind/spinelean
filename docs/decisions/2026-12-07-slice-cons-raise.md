# Enumerator の `each_slice`・`each_cons` のブロックを例外で抜けてよい形に広げる（2026-12-07）

## 背景

Enumerator の `each_slice(n) { ... }`・`each_cons(n) { ... }` の約束（`enumr_each_slice_stopsG`・`enumr_each_cons_stopsG`）は、
利用者のブロックが `break` だけで抜ける形（`PackStopsW`）だった。ブロックの中で `raise` して外の `rescue` に来るメソッドの仕様は
書けなかった。また、`each_slice`・`each_cons` の Enumerator を `with_index` に渡す道（例外で抜けてよい形）もなかった
（docs/decisions/2026-12-07-rev-ewi-raise.md の次の作業）。

## 決めたこと

- `each_slice`・`each_cons` は、利用者のブロックを中の `%each_pack` に渡すブロックの中から呼ぶ。利用者のブロックが例外で抜けると、
  その例外は中の `%each_pack` を通って出てくるので、中の約束も例外で抜けてよい形（`ChunkStopsE`）で受け取る。
  `reverse_each`（中に渡すのは値を集めるだけのブロックなので、中は `ChunkStopsW` でよい）とはここが違う
- ブロックの1回ぶんの補題を例外の場合まで広げ（`slice_blk_stepE`・`cons_blk_stepE`）、元の `slice_blk_step`・`cons_blk_step` はその系に
  書き直した（`Q` に「`break` で抜けた」を足して当てはめ、例外の場合は起きないことを言う）
- 一般形 `enumr_each_slice_stopsGE`・`enumr_each_cons_stopsGE` を足した。中の約束の形が違う（`ChunkStopsW` と `ChunkStopsE`）ので、
  元の `enumr_each_slice_stopsG`・`enumr_each_cons_stopsG` は系にできず、そのまま残した
- Enumerator にした形 `enumr_slice_enumr_chunkStopsE`・`enumr_cons_enumr_chunkStopsE` を足し、`with_index` の一般の仕様
  `enumr_with_index_stopsE` にそのまま渡せるようにした
- 一番内側（`n.times`・Range・配列の `each`）を `reverse_each` で `m` 段包んだ Enumerator への当てはめ
  `revChainS_each_slice_stopsE`・`revChainS_each_cons_stopsE` は `m ≤ 1` に限った。`each_slice`・`each_cons` が中のブロックの中で作る
  配列の番地が、内側の段の配列の番地（`L, L + 1, …`）と重ならないことを言うには、値を渡すときのヒープが `L + m` より長いことが要る。
  `reverse_each` の重ねの約束はこれを言わない。`m ≤ 1` に要る「`L` より長い」だけを `revChainS_chunkStopsEL` で足した
  （`revChainS_chunkStopsE` はその系に書き直した）

意味論は変えていない。

## 仕様

- `tests/programs/slice_cons_raise.rb`・`Specs/SliceConsRaise.lean`
  - `slice_wi_raise(n, k, m)`: `n.times.each_slice(k).with_index(1) { |s, i| raise IndexError if i > m; t += s.length }`。
    `min n.toNat (m.toNat * k)`
  - `rev_slice_raise(lo, hi, k, m)`: `(lo..hi).each.reverse_each.each_slice(k) { |s| raise IndexError if c >= m; ... }`。
    `min L (m.toNat * k)`（`L` は Range の要素の数）
  - `rev_cons_raise(n, m)`: `n.times.reverse_each.each_cons(2) { |w| raise IndexError if w[1] < m; t += w[0] * w[1] }`。
    隣り合う2つの積を、後ろの値が `m` より小さくなる手前まで足した和

## 残すこと

- `reverse_each` を2段以上重ねた Enumerator の `each_slice`・`each_cons`（値を渡すときのヒープの長さを重ねの約束に足す）
- `each_slice`・`each_cons` の Enumerator の `each_with_index`（`enumr_each_with_index_stopsE` に渡す）

## Spinel との差

`tests/programs/slice_cons_raise.rb` は CRuby・Spinel・意味論で一致する。
