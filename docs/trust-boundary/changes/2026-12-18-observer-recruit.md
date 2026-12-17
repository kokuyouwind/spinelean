# 段階293: 通知の途中の新しい登録で RuntimeError になる Observable と、組を消す count・sum・分解するブロックの仕様

docs/decisions/2026-12-18-observer-recruit.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`sum_hash_key_acc`** | `h.sum { \|k, v\| ... }` で、ブロックが組を消し、値を書き換えてよい版（HashIterDeleteLemmas.lean） |
| **`blockLoop_hash_err`**・**`each_hash_err`** | `h.each { ... }` の `j` 回目のブロックが例外で止まると、繰り返しも同じ例外で止まり、`each` の数は元に戻る（HashEachRaiseLemmas.lean） |
| **`table_call_rest_error`**・**`table_call_opt_error`** | 可変長引数・既定引数のメソッドの本体が例外で止まる呼び出し（`table_call_error` の版） |
| **`pairs_m_call`** | tests/programs/hash_map_delete.rb の `pairs_m(h)`（`\|(k, v)\|` で分解するブロックの `map`）が、`pairs(h)` と同じ組を並べた配列を返し、同じ組を消すこと（Specs/HashMapDelete.lean） |
| **`pairs_count_loop`**・**`pair_count_call`**・**`pair_sum_call`** | `pair_count(h)`・`pair_sum(h)` が、`pairs(h)` が出す組の数・キーの和を返し、同じ組を消すこと |
| **`add_body_err`**・**`add_observer_default_err`** | Observable の `add_observer` を通知の途中に新しい観測する側で呼ぶと RuntimeError で止まり、状態を変えない（Specs/Observable.lean） |
| **`recruiter_update`**・**`notify_recruit`** | `Recruiter`（`update` で新しい観測する側を足す）を含む通知は、前の観測する側に通知した後 RuntimeError で止まり、後ろには通知せず、`@observer_state` は真のまま |

## 主張の変更

凍結した主張は変えていない。既存の定理の主張も変えていない（足しただけ）。

## 意味論の範囲

意味論は変えていない。tests/programs/hash_map_delete.rb に `pairs_m`・`pair_count`・`pair_sum`、tests/programs/observable.rb に
`Recruiter` を足した（CRuby・Spinel・意味論が一致。Spinel が RuntimeError の後もキーを残すのは既存の下書き
reports/2026-12-02-hash-each-add-key-kept.md）。
