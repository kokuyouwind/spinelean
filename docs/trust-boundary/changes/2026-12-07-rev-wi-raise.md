# `reverse_each` の重ねのブロックつき `with_index(o)` を例外で抜ける形

docs/decisions/2026-12-07-rev-wi-raise.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`revSrc_with_index_stopsE`** | 一番内側（`n.times`・Range・配列の `each`）の Enumerator の `with_index(o) { ... }` は、値の列の `i` 番目と添字 `o + i` をブロックに渡し、ブロックは成功して進むか `break` か例外で抜けてよい（`RevWiStopsLemmas.lean`） |
| **`revChainS_with_index_stopsE`** | 一番内側を `reverse_each` で `m` 段包んだ Enumerator の `with_index(o) { ... }` の同じ形（値は `revIter m ys`） |
| **`Specs.RevWiRaise.rev_wraise_call`** | `n.times.reverse_each.with_index(1) { \|x, i\| raise IndexError if i > m; t += x * i }` を `rescue IndexError` で囲んだメソッドは `rsumTo n.toNat (min n.toNat m.toNat)` を返す（`tests/programs/rev_wi_raise.rb`） |
| **`Specs.RevWiRaise.range_rev_wraise_call`** | 一番内側を `(lo..hi).each` にした同じ形は `rrsumTo lo L (min L m.toNat)` を返す（`L` は Range の長さ） |
| `Specs.RevWiRaise.revIter1_range_get` | 1回並べ直した Range の列の `i` 番目は `lo + (L - 1 - i)` |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/rev_wi_raise.rb` を足した（CRuby・Spinel・意味論の出力が一致する）。

## 信頼する基盤

変えていない。
