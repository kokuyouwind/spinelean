# 段階131: reverse_each の Enumerator を reverse_each で包んだ Enumerator の next

docs/decisions/2026-12-07-enumerator-rev-rev-next.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_reverse_each_stopsG`** | Enumerator の `reverse_each { ... }` の一般形。ヒープの長さ `L` から呼び、中の `%each_pack` の約束を長さ `L + 1` の前提で、書き換えてよい番地 `Win` と値の関係 `Rin` つきで受け取る（`EnumrRevNextLemmas.lean`） |
| **`enumr_reverse_each_stopsWL`**・**`enumr_rev_enumr_packStopsWL`** | 中の約束を、長さ `L` ごとに「後ろの番地のうち `L` だけを書き換えない」形で受け取る `reverse_each` と、その Enumerator の `%each_pack`（`EnumrRevRevLemmas.lean`） |
| **`times_rev_rev_next`**・**`times_rev_rev_next_end`** | `n.times.reverse_each.reverse_each` の `next` は `i` 番目に `i` を返し、最後まで回ったら StopIteration |
| `times_rev_rev_src` | 上の補題の部品 |
| **`Specs.EnumeratorRevRevNextSpec.rev_rev_count_call`** | `n.times.reverse_each.reverse_each` を `loop` と `next` で最後まで回した回数は `n.toNat`（`tests/programs/enumerator_rev_rev_next_spec.rb`） |
| **`Specs.EnumeratorRevRevNextSpec.rev_rev_last_call`** | 最後に返った値は、`0 < n` なら `n - 1`、そうでなければ nil |

## 主張の変更

凍結した主張は変えていない。凍結していない `enumr_reverse_each_stopsL` は、主張を変えずに上の一般形の系にした。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/enumerator_rev_rev_next_spec.rb` を足した（CRuby・Spinel・意味論の出力が一致する）。
