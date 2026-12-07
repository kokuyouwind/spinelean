# 段階130: reverse_each の Enumerator を each_cons で包んだ Enumerator の next

docs/decisions/2026-12-07-enumerator-rev-cons-next.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_each_cons_stopsG`** | Enumerator の `each_cons(n) { ... }` の一般形。中の `%each_pack` の約束を、呼び出しの時点のヒープの長さ `L` ごとに、書き換えてよい番地 `Win L` と値の関係 `Rin L` つきで受け取る（`EnumrConsNextLemmas.lean`） |
| **`enumr_each_cons_stopsL`**・**`enumr_cons_enumr_packStopsL`** | 上の、中のブロックに番地 `L` だけを書き換えさせない場合と、その Enumerator の `%each_pack` |
| **`times_rev_cons_next`**・**`times_rev_cons_next_end`** | `n.times.reverse_each.each_cons(m)` の `next` は `i` 番目に `(timesVals n).reverse` の `i` 番目からの `m` 個の新しい配列を返し、最後まで回ったら StopIteration（`EnumrRevConsLemmas.lean`） |
| `times_rev_cons_src` | 上の補題の部品 |
| **`Specs.EnumeratorRevConsNextSpec.rev_cons_count_call`** | `n.times.reverse_each.each_cons(w)` を `loop` と `next` で最後まで回した回数は `n.toNat + 1 - w`（`tests/programs/enumerator_rev_cons_next_spec.rb`） |
| **`Specs.EnumeratorRevConsNextSpec.first_rev_cons_call`** | `w ≤ n` なら最初の窓は `(timesVals n).reverse.take w` |

## 主張の変更

凍結した主張は変えていない。凍結していない補題で、次のものを変えた。

- `enumr_each_cons_stopsW`（段階127）: 主張は同じで、上の一般形の系にした
- `ConsInv`・`ConsInv.env`・`ConsInv.append`・`cons_blk_step`（段階127 の部品）: 窓の配列の番地が入る範囲 `Wq` を `ConsInv` の引数に足し、
  中のブロックが書き換えてよい番地を `W j ∨ h.length ≤ j` から引数 `Wi` に一般化した（段階127 の形は `Wq q := h.length ≤ q`・
  `Wi j := W j ∨ h.length ≤ j` を入れたもの）

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/enumerator_rev_cons_next_spec.rb` を足した（CRuby・Spinel・意味論の出力が一致する）。
