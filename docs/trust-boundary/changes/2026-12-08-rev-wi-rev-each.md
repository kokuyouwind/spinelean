# 一番内側を `reverse_each` の重ねにした `with_index(o)` の Enumerator を `reverse_each` で包んで回す形

docs/decisions/2026-12-08-rev-wi-rev-each.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`revSrc_chunkStopsEd`** | 一番内側の Enumerator の `%each_pack` の `ChunkStopsE` を、ブロックが Enumerator の番地より後ろの番地を書き換えてよい形で（`EnumrRevSrcLemmas.lean`） |
| `revSrc_chunkStopsE` | 主張は変えず、上の系として証明し直した |
| **`revChainS_chunkStopsEMd`** | `reverse_each` の `m` 段の重ねの `%each_pack` を、ブロックが Enumerator の番地より後ろの番地を書き換えてよい形で（`EnumrRevSrcLemmas.lean`） |
| `revChainS_chunkStopsEM` | 主張は変えず、上の系として証明し直した |
| **`wi_reverse_each_stopsEL`** | `wi_reverse_each_stopsE` の、中の Enumerator の前提をヒープの長さが `L + 1` のときだけで受ける形（`WiRevEachLemmas.lean`） |
| `wi_reverse_each_stopsE` | 主張は変えず、上の系として証明し直した |
| **`revChainS_wi_reverse_each_stopsE`** | `reverse_each` の重ねの `with_index(o)` の Enumerator を `reverse_each { ... }` で回すと、`i` 回目に組 `[zs[n - 1 - i], o + (n - 1 - i)]`（`zs = revIter m ys`）を渡し、ブロックは成功して進むか `break` か例外で抜けてよい（`RevWiRevEachLemmas.lean`） |
| **`Specs.RevWiRevSrc.rev_wi_rev_down_call`** | `xs.each.reverse_each.with_index(1).reverse_each { \|x, i\| raise IndexError if i < m; t += x * i }` を `rescue` で囲んだメソッドは、前から `min L (L + 1 - m).toNat` 個の要素に後ろから数えた位置を掛けた和を返し、出力を変えない |
| **`Specs.RevWiRevSrc.range_rev_wi_rev_call`** | `(lo..up).each.reverse_each.with_index(1).reverse_each { \|x, i\| break if x > m; t += x * i }` のメソッドは、前から `m` 以下の要素に後ろから数えた位置を掛けた和を返し、出力を変えない |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない（`revSrc_chunkStopsE`・`revChainS_chunkStopsEM`・`wi_reverse_each_stopsE` は
証明だけを一般形の系に直した）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/rev_wi_rev_src.rb` を足した（CRuby と意味論の出力が一致する。
Spinel はコンパイル時に断る）。
