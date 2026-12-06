# 段階128: Enumerator を受け手にした reverse_each の一般の仕様と next

docs/decisions/2026-12-07-enumerator-rev-next.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_reverse_each_stopsW`** | 受け手の Enumerator の `%each_pack` が値の列 `ys` を順に渡して終わるなら、その `reverse_each { ... }` は `ys.reverse` を順に渡して終わる（`EnumrRevNextLemmas.lean`。ブロックは `break` で抜けてよい） |
| **`enumr_rev_enumr_packStopsW`** | その `reverse_each` の Enumerator の `%each_pack` も同じ |
| **`enumr_reverse_each_enumr`** | ブロックなしの `e.reverse_each`（`e` は Enumerator）は、`e` と `reverse_each` を覚えた新しい Enumerator を作る |
| **`times_rev_next`**・**`times_rev_next_end`** | `n.times.reverse_each` の `next` は `i` 番目に `n - 1 - i` を返し、最後まで回ったら StopIteration |
| `enumrRevBody`・`builtinEnumTarget_enumrRev`・`enumr_rev_enumr_pack_unfold`・`times_rev_src` | 上の補題の部品 |
| **`Specs.EnumeratorRevNextSpec.rev_count_call`** | `n.times.reverse_each` を `loop` と `next` で最後まで回した回数は `n.toNat`（`tests/programs/enumerator_rev_next_spec.rb`） |
| **`Specs.EnumeratorRevNextSpec.first_rev_call`** | `0 < n` なら `n.times.reverse_each.next` は `n - 1` |

## 主張の変更

変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/enumerator_rev_next_spec.rb` を足した（CRuby・Spinel・意味論の出力が一致する）。
