# 段階132: reverse_each を何段でも重ねた Enumerator の next

docs/decisions/2026-12-07-enumerator-rev-deep-next.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`revChain_chunkStopsL`** | `n.times` を `reverse_each` で `m` 段包んだ Enumerator の `%each_pack` は、書き換えてよい番地が呼び出しの時点のヒープの長さ `L` から `m` 個の番地を含まなければ、`m` 回並べ直した列を順にブロックに渡す（段数の帰納法。`EnumrRevDeepLemmas.lean`） |
| **`revChain_packSeqR`**・**`revChain_nextOkNil`**・**`revChain_restartable`** | 上の Enumerator の `next` の前提（深さ `2m`） |
| **`times_revN_next`**・**`times_revN_next_end`** | `m + 1` 段の `next` は `i` 番目に、`m + 1` が偶数なら `i`、奇数なら `n - 1 - i` を返し、最後まで回ったら StopIteration |
| `revIter_eq`・`revIter_times_get`・`RevChain.of_get`・`RevChain.append`・`chunkStopsW_weakenR` | 上の補題の部品 |
| **`Specs.EnumeratorRevDeepNextSpec.rev3_count_call`** | `n.times.reverse_each.reverse_each.reverse_each` を `loop` と `next` で最後まで回した回数は `n.toNat`（`tests/programs/enumerator_rev_deep_next_spec.rb`） |
| **`Specs.EnumeratorRevDeepNextSpec.rev3_last_call`**・**`rev3_last_pos`** | 最後に返った値は、`0 < n` なら 0、そうでなければ nil |

## 主張の変更

凍結した主張は変えていない。既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/enumerator_rev_deep_next_spec.rb` を足した（CRuby・Spinel・意味論の出力が一致する）。
