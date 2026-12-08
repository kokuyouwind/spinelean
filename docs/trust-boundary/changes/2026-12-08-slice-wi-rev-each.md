# 一番内側を `each_slice`・`each_cons` にした `with_index(o)` の Enumerator を `reverse_each` で包んで回す形

docs/decisions/2026-12-08-slice-wi-rev-each.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`slice_blk_stepEQ`** | `each_slice` の `%each_pack` に渡すブロックの1回ぶんを、区切りの配列の番地の条件 `Wq` つきで（`EnumrSliceNextLemmas.lean`） |
| `slice_blk_stepE` | 主張は変えず、上の系として証明し直した |
| **`cons_blk_stepEF`** | `each_cons` の同じ1回ぶんで、渡す窓の写しの番地が呼び出しより後ろにあることも渡す（`EnumrConsNextLemmas.lean`） |
| `cons_blk_stepE` | 主張は変えず、上の系として証明し直した |
| **`enumr_each_slice_stopsGEF`**・**`enumr_each_cons_stopsGEF`** | Enumerator の `each_slice(n) { ... }`・`each_cons(n) { ... }` が渡す配列の番地が呼び出しより後ろにあることも言う形（`SliceConsStopsELemmas.lean`） |
| `enumr_each_slice_stopsGE`・`enumr_each_cons_stopsGE` | 主張は変えず、上の系として証明し直した |
| **`revChainS_each_slice_stopsEW`**・**`revChainS_each_cons_stopsEW`** | `reverse_each` の重ねの `each_slice(n)`・`each_cons(n)` で、ブロックが Enumerator より後ろで呼び出しより前の番地を書き換えてよい形 |
| `revChainS_each_slice_stopsE`・`revChainS_each_cons_stopsE` | 主張は変えず、上の系として証明し直した |
| **`wi_reverse_each_stopsELR`** | `with_index(o).reverse_each` で、中の Enumerator が渡す値をヒープの関係 `R0` で受ける形（`WiRevEachLemmas.lean`） |
| `wi_reverse_each_stopsEL` | 主張は変えず、上の系として証明し直した |
| **`revChainS_slice_wi_reverse_each_stopsE`**・**`revChainS_cons_wi_reverse_each_stopsE`** | `each_slice(n)`・`each_cons(n)` の `with_index(o)` の Enumerator を `reverse_each { ... }` で回すと、`i` 回目に組 `[x, o + (S - 1 - i)]`（`x` は後ろから `i` 番目の区切り・窓の新しい配列）を渡し、ブロックは成功して進むか `break` か例外で抜けてよい（`SliceWiRevEachLemmas.lean`） |
| **`Specs.SliceWiRevEach.slice_wi_rev_call`** | `n.times.each_slice(k).with_index(1).reverse_each { \|s, i\| raise IndexError if i < m; t += s.length }` を `rescue` で囲んだメソッドは `n - min n ((m - 1).toNat * k)` を返し、出力を変えない |
| **`Specs.SliceWiRevEach.cons_wi_rev_call`** | `n.times.each_cons(k).with_index(1).reverse_each { \|w, i\| break if i < m; t += w.length }` のメソッドは `k * min S (S + 1 - m).toNat`（`S = n + 1 - k`）を返し、出力を変えない |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない（上の表で系と書いた8つは、証明だけを一般形の系に直した）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/slice_wi_rev_each.rb` を足した（CRuby と意味論の出力が一致する。
Spinel はコンパイル時に断る）。
