# 段階129: reverse_each の Enumerator を包んだ Enumerator の next

docs/decisions/2026-12-07-enumerator-rev-chain-next.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_reverse_each_stopsL`** | Enumerator の `reverse_each { ... }` を、ヒープの長さが `L` の状態から呼ぶ形（`ChunkStopsW` の前提 `s.heap.length = L`）。ブロックが番地 `L`（集めた値の配列 `%r`）を書き換えなければ、値の列を後ろから渡す。値を渡すときのヒープは `L` より長い（`EnumrRevNextLemmas.lean`） |
| **`enumr_each_slice_stopsG`** | Enumerator の `each_slice(n) { ... }` の一般形。中の `%each_pack` の約束を、呼び出しの時点のヒープの長さ `L` ごとに、書き換えてよい番地 `Win L` と値の関係 `Rin L` つきで受け取る（`EnumrSliceNextLemmas.lean`） |
| **`enumr_each_slice_stopsL`**・**`enumr_slice_enumr_packStopsL`** | 上の、中のブロックに番地 `L` だけを書き換えさせない場合と、その Enumerator の `%each_pack` |
| **`chunkStopsW_fwdH`**・**`chunkStopsW_layerH`** | 受け渡しの段で、ヒープについての前提を中の呼び出しへ渡す（`EnumrRevChainLemmas.lean`） |
| **`enumr_rev_enumr_chunkStopsL`** | `reverse_each` の Enumerator の `%each_pack` の、長さ `L` ごとの形 |
| **`restartable_enumr`** | 受け手が Enumerator の Enumerator の `%restartable` は受け手のそれを返す |
| **`times_rev_slice_next`**・**`times_rev_slice_next_end`** | `n.times.reverse_each.each_slice(m)` の `next` は `i` 番目に `(timesVals n).reverse` の `i` 番目の区切りの新しい配列を返し、最後まで回ったら StopIteration |
| `sliceLen_le`・`times_rev_slice_src` | 上の補題の部品 |
| **`Specs.EnumeratorRevChainNextSpec.rev_slice_count_call`** | `n.times.reverse_each.each_slice(w)` を `loop` と `next` で最後まで回した回数は `sliceLen n.toNat w`（`tests/programs/enumerator_rev_chain_next_spec.rb`） |
| **`Specs.EnumeratorRevChainNextSpec.first_rev_slice_call`** | `0 < n` なら最初の組は `(timesVals n).reverse.take w` |

## 主張の変更

凍結した主張は変えていない。凍結していない補題で、次のものを変えた。

- `enumr_reverse_each_stopsW`（段階128）・`enumr_each_slice_stopsW`（段階126）: 主張は同じで、上の一般形の系にした
- `SliceInv`・`SliceInv.env`・`SliceInv.append`・`slice_blk_step`（段階126 の部品）: 組み立てかけの配列の番地の範囲を
  `h.length ≤ q` から引数 `Wq` に、中のブロックが書き換えてよい番地を `W j ∨ h.length ≤ j` から引数 `Wi` に一般化した
  （段階126 の形は `Wq q := h.length ≤ q`・`Wi j := W j ∨ h.length ≤ j` を入れたもの）

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/enumerator_rev_chain_next_spec.rb` を足した（CRuby・Spinel・意味論の出力が一致する）。
