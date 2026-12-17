# 段階290: Observable の通知の途中で呼ぶメソッドを書き換える形の仕様

docs/decisions/2026-12-17-observer-switch.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`hashSkipW_key_mem`**・**`hashSkipW_key_not_mem`** | いまの組のキーの並びが始めたときのキーの並びの部分列なら、`i` 回目は始めたときの `i` 番目のキーが残っていればそのキーといまの値を渡し、消えていれば飛ばす（HashEachDeleteLemmas.lean） |
| **`blockLoop_hash_key_inv`**・**`each_hash_key_inv`** | ブロックが組を消し、値を書き換えてよい `h.each { \|k, v\| ... }` を、組ごとの不変条件で示す |
| **`each_hash_del_inv`** | 主張は前の段階のまま。`each_hash_key_inv` の系にした |
| **`NotifiedM`**・**`NotifiedD.toM`** | 呼ばれる側が組を消し、組の値を書き換えてよい版の通知の関係。`NotifiedD` はその特別な場合（Specs/Observable.lean） |
| **`notify_changed_mut`** | changed なら、`notify_observers(*xs)` は始めたときのキーの順に、キーがまだあればそのときの値のメソッドを呼び、なければ飛ばして、false を返す |
| **`notify_changed_del`** | 主張は前の段階のまま。`notify_changed_mut` の系にした |
| **`add_body_ins`**・**`add_observer_ins`** | `add_observer(o, :f)` は `@observer_peers[o] = :f`（登録済みなら値を書き換える。通知の途中では登録済みのときだけ） |
| **`add_body_peers`**・**`add_observer_new`** | 主張は前のまま。上の系にした |
| **`watcher_deliver`** | `Watcher#deliver(item)` は `@out` に `[@name, :deliver, item]` を足す |
| **`switcher_update`** | `Switcher#update(*args)` は `@calls` を増やし、`@out` に `[:switch, args]` を足し、`add_observer(@target, :deliver)` で `@target` の呼ぶメソッドを書き換える |
| **`notify_switcher_watcher`** | 先頭の `Switcher` が通知の途中で後ろの `Watcher` の呼ぶメソッドを `:deliver` に変えると、その `Watcher` には `deliver(x)` が届く |

## 主張の変更

凍結した主張は変えていない。`hashSkipW_mem`・`hashSkipW_not_mem`・`blockLoop_hash_del_inv`（前の段階の補題）は、キーで追う強い形
（`hashSkipW_key_mem`・`hashSkipW_key_not_mem`・`blockLoop_hash_key_inv`）に置き換えて消した（ほかから使われていなかった）。
`each_hash_del_inv`・`notify_changed_del`・`add_body_peers`・`add_observer_new` の主張は同じで、証明を一般の定理の系にした。
tests/programs/observable.rb に `Switcher` を足したので、`program_output` の出力の文字列が1行増え、生成部分の定理の前に
`set_option maxHeartbeats 400000 in` が付いた（harness/targets.txt の `heartbeats=400000`）。

## 意味論の範囲

変えていない。テストプログラム tests/programs/observable.rb に、通知の途中で後ろの観測する側の呼ぶメソッドを変える観測する側を
足した（CRuby・Spinel・意味論が一致）。

## 信頼する基盤

変えていない（`bin/spinelean` が生成部分に `set_option maxHeartbeats` を書けるようにしただけで、定理の主張は Ruby のファイルから
作ったものと一致するかを `make check` が見るのは同じ）。
