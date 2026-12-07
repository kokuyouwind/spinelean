# 段階134: 一番内側を配列・Range にした reverse_each の重ね

docs/decisions/2026-12-07-enumerator-rev-src.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`revChainS_chunkStopsL`** | `n.times`・Range の `each`・配列の `each` の Enumerator を `reverse_each` で `m` 段包んだ Enumerator の `%each_pack` は、書き換えてよい番地が呼び出しの時点のヒープの長さ `L` から `m` 個の番地を含まなければ、一番内側の値の列 `ys` を `m` 回並べ直した列を順にブロックに渡す（`revChain_chunkStopsL` の一般化。`EnumrRevSrcLemmas.lean`） |
| **`revChainS_packSeqR`**・**`revChainS_nextOkNil`**・**`revChainS_restartable`** | 上の Enumerator の `next` の前提（深さ `2m`）。`%restartable` と `%next_ok` は一番内側が配列でないとき |
| **`revS_next`**・**`revS_next_end`** | 一番内側が `n.times` か Range の、`m + 1` 段の `next` は `i` 番目に `revIter (m + 1) ys` の `i` 番目を返し、最後まで回ったら StopIteration |
| **`restartable_range`** | 受け手が Range の Enumerator の `%restartable` は true |
| `RevSrc`・`RevSrc.Holds`・`RevSrc.Fixed`・`RevChainS`・`RevChainS.of_get`・`RevChainS.append`・`RevChain.toS`・`revSrc_packStopsW`・`revSrc_nextOkNil` | 上の補題の部品 |
| **`Specs.EnumeratorRevSrcNextSpec.rrev3_count_call`** | `(lo..hi).each.reverse_each.reverse_each.reverse_each` を `loop` と `next` で最後まで回した回数は Range の長さ（`tests/programs/enumerator_rev_src_next_spec.rb`） |
| **`Specs.EnumeratorRevSrcNextSpec.rrev3_last_call`**・**`rrev3_last_pos`** | 最後に返った値は、`lo ≤ hi` なら `lo`、そうでなければ nil |

## 主張の変更

凍結した主張は変えていない。既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/enumerator_rev_src_next_spec.rb` を足した（CRuby・Spinel・意味論の出力が一致する）。
