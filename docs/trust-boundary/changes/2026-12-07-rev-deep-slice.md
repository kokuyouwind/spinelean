# `reverse_each` を何段も重ねた Enumerator の `each_slice`・`each_cons` と、`each_slice` の Enumerator の `each_with_index`

docs/decisions/2026-12-07-rev-deep-slice.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_reverse_each_stopsGEM`** | Enumerator の `reverse_each { ... }` の一般形の、中の `%each_pack` が値を渡すときのヒープの長さの下限 `M` を外へ伝える形（`EnumrRevNextLemmas.lean`）。`enumr_reverse_each_stopsGE` はその `M = 0` の系に書き直した |
| **`revChainS_chunkStopsEM`** | 一番内側の Enumerator を `reverse_each` で `m` 段重ねた Enumerator の `%each_pack` が、`1 ≤ m` なら長さ `L + m` 以上のヒープで値を渡す形（`EnumrRevSrcLemmas.lean`）。`revChainS_chunkStopsEL` はその系に書き直した |
| `chunkStopsE_weakenR` | `EnumrRevSrcLemmas.lean` から `YieldProtocol.lean` へ移した（主張は同じ） |
| **`Specs.RevDeepSlice.rev2_slice_raise_call`** | `(lo..hi).each.reverse_each.reverse_each.each_slice(k) { ... }` で最初の `m` 個の区切りの長さを足して IndexError で抜けるメソッドは `min L (m.toNat * k)` を返す（`tests/programs/rev_deep_slice.rb`） |
| **`Specs.RevDeepSlice.rev2_cons_raise_call`** | `n.times.reverse_each.reverse_each.each_cons(2) { \|w\| raise IndexError if w[1] > m; t += w[0] * w[1] }` は、隣り合う2つの積を後ろの値が `m` を越える手前まで足した和 `consSumUp (min (L - 1) m.toNat)` を返す |
| **`Specs.SliceEwiRaise.slice_ewi_raise_call`** | `n.times.each_slice(k).each_with_index { \|s, i\| raise IndexError if i >= m; t += s.length }` を `rescue IndexError` で囲んだメソッドは `min n.toNat (m.toNat * k)` を返す（`tests/programs/slice_ewi_raise.rb`） |

## 主張の変更

凍結した主張は変えていない。

強めた補題（承認は要らない一般化）:

- `revChainS_each_slice_stopsE`・`revChainS_each_cons_stopsE`: 前提 `m ≤ 1` を外した。前の主張は、新しい主張に `m ≤ 1` の場合を
  当てはめたものとして従う。使っていた `Specs/SliceConsRaise.lean` の3か所は、前提の引数を消しただけ

`enumr_reverse_each_stopsGE`・`revChainS_chunkStopsEL` は主張を変えず、強めた新しい補題の系として証明だけを書き直した。
`scripts/statement-diff.sh`（基準 1af1664）で、型が変わった名前は `revChainS_each_slice_stopsE`・`revChainS_each_cons_stopsE` の2つだけ、値が変わった定義と消えた名前は 0 個と確かめた。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/rev_deep_slice.rb`（CRuby・Spinel・意味論の出力が一致する）と
`tests/programs/slice_ewi_raise.rb`（CRuby と意味論が一致する。Spinel は `each_slice` の Enumerator に続く `each_with_index` を
コンパイル時に断るので `spinel-refuses` 注釈）を足した。

## 信頼する基盤

変えていない。
