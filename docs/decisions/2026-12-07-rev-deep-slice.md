# `reverse_each` を何段も重ねた Enumerator の `each_slice`・`each_cons` と、`each_slice` の Enumerator の `each_with_index`（2026-12-07）

## 背景

docs/decisions/2026-12-07-slice-cons-raise.md で、一番内側（`n.times`・Range・配列の `each`）を `reverse_each` で `m` 段包んだ
Enumerator の `each_slice(n) { ... }`・`each_cons(n) { ... }` の約束（`revChainS_each_slice_stopsE`・`revChainS_each_cons_stopsE`）を
足したが、`m ≤ 1` に限っていた。`each_slice`・`each_cons` は値を受けるたびにヒープの末尾に配列を作る。その番地が、`reverse_each` の
それぞれの段が値を集める配列の番地（呼び出しの時点のヒープの長さ `L` から `L + m - 1`）と重ならないことを言うには、値を渡すときの
ヒープの長さが `L + m` 以上であることが要る。重ねの約束（`revChainS_chunkStopsEL`）は「`L` より長い」しか言っていなかった。

## 決めたこと

- `reverse_each` の一般形に、値を渡すときのヒープの長さの下限を伝える形 `enumr_reverse_each_stopsGEM` を足した。中の `%each_pack` が
  値を渡すときのヒープがいつも `M` 以上の長さなら、外へ値を渡すときのヒープも `M` 以上の長さになる。`reverse_each` は中が全部
  渡し終えてから外へ値を渡し、ヒープは縮まないので、集める途中の不変条件と渡す途中の不変条件に「`M` 以上」を足すだけで済んだ。
  元の `enumr_reverse_each_stopsGE` は `M = 0` の系に書き直した
- 重ねの約束に `revChainS_chunkStopsEM`（`1 ≤ m` なら値を渡すときのヒープの長さは `L + m` 以上）を足した。段数 `m` の帰納法で、
  中の段の「`L + 1 + m` 以上」を `enumr_reverse_each_stopsGEM` の `M` に渡す。元の `revChainS_chunkStopsEL` はその系に書き直した
- `revChainS_each_slice_stopsE`・`revChainS_each_cons_stopsE` から `m ≤ 1` の前提を外した（強化）。中の段が書き換えてよい番地を
  「`L` から `L + m - 1` のどれでもない」にした
- `each_slice` の Enumerator の `each_with_index` は、すでにある `enumr_slice_enumr_chunkStopsE` と `enumr_each_with_index_stopsE` を
  つなげば書けたので、仕様の例だけを足した

意味論は変えていない。

## 仕様

- `tests/programs/rev_deep_slice.rb`・`Specs/RevDeepSlice.lean`
  - `rev2_slice_raise(lo, hi, k, m)`: `(lo..hi).each.reverse_each.reverse_each.each_slice(k) { |s| raise IndexError if c >= m; ... }`。
    `min L (m.toNat * k)`（`L` は Range の要素の数）
  - `rev2_cons_raise(n, m)`: `n.times.reverse_each.reverse_each.each_cons(2) { |w| raise IndexError if w[1] > m; t += w[0] * w[1] }`。
    隣り合う2つの積を、後ろの値が `m` を越える手前まで足した和
- `tests/programs/slice_ewi_raise.rb`・`Specs/SliceEwiRaise.lean`
  - `slice_ewi_raise(n, k, m)`: `n.times.each_slice(k).each_with_index { |s, i| raise IndexError if i >= m; t += s.length }`。
    `min n.toNat (m.toNat * k)`

## Spinel との差

`tests/programs/rev_deep_slice.rb` は CRuby・Spinel・意味論で一致する。`tests/programs/slice_ewi_raise.rb` は、Spinel が
`each_slice` の Enumerator に続く `each_with_index` をコンパイル時に断る（`unsupported call ... each_with_index`）ので
`spinel-refuses` 注釈をつけた。`with_index` に続く呼び出しを断るのと同じ種類の制限で、バグ報告の下書きは足さない。
