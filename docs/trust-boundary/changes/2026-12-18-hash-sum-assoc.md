# 段階294: 引数が1つのブロックの Hash#sum と、組を分解するブロックで数える・足す仕様

docs/decisions/2026-12-18-hash-sum-assoc.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`sum_assoc_hash_key_acc`** | `h.sum { \|e\| ... }`（`%sum_assoc`）で、ブロックが組を消し、値を書き換えてよい版（HashIterDeleteLemmas.lean） |
| **`sendBlock_hash_count_assoc`**・**`sendBlock_hash_sum_assoc`**・**`blockSendO_count_assoc`**・**`blockSendO_sum_assoc`** | 引数が1つのブロックの `count`・`sum` は組の配列を渡す繰り返し |
| **`hash_delete_int`** | Integer のキーの `h.delete(x)`（Specs/HashMapDelete.lean から HashLemmas.lean に移した。主張は同じ） |
| **`pairs_m_loop`**・**`pair_count_m_call`**・**`pair_sum_m_call`** | tests/programs/hash_map_delete.rb の `pair_count_m(h)`・`pair_sum_m(h)`（`\|(k, v)\|` で分解するブロックの `count`・`sum`）が、`pair_count`・`pair_sum` と同じ値を返し、同じ組を消すこと（Specs/HashMapDelete.lean） |
| **`watcherStep_some`**・**`updHeap_keyOk`**・**`watchersRun_keyOk`**・**`watchersRun_fields`** | `Watcher` の並びへの通知が、並びにない番地の表と Hash のキーにできるかを変えないこと（Specs/Observable.lean） |
| **`notify_recruit_watchers`** | `notify_recruit` の前の観測する側を `Watcher` の並びにした例。前提は通知の前のヒープについて書く |

## 主張の変更

凍結した主張は変えていない。既存の定理の主張も変えていない（`stepMoreO`・`hashBangSendO` の引数に Integer のモードを足したので、
`stepMoreO` を `show` で書いていた証明5か所と、`DenoteProof.lean` の `stepMoreO_congr` などの引数を合わせた）。

## 意味論の範囲

引数が1つのブロックの Hash の `sum`（`%sum_assoc`、引数なしと初期値1つ）を意味論に入れた（前は対象外）。組の配列 `[k, v]` を1つ
渡す。tests/programs/hash_map_delete.rb に `pair_count_m`・`pair_sum_m` と `h.sum { |(k, v)| ... }`・`h.sum(5) { |e| ... }` を足した
（CRuby・Spinel・意味論が一致）。

## 信頼する基盤

変えていない。
