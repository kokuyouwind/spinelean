# 段階289: Observable の通知の途中で観測する側を外す形の仕様

docs/decisions/2026-12-17-observer-unsubscribe.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`hashSkipW_mem`**・**`hashSkipW_not_mem`** | いまの組が始めたときの組の部分列で、始めたときのキーが重ならなければ、`i` 回目は始めたときの `i` 番目の組が残っていればそれを渡し、消えていれば飛ばす（HashEachDeleteLemmas.lean） |
| **`blockLoop_hash_del_inv`**・**`each_hash_del_inv`** | ブロックが組を消してよい `h.each { \|k, v\| ... }` を、組ごとの不変条件で示す（`each_hash_inv` の、組が消えてよい版） |
| **`NotifiedD`**・**`NotifiedD.of_notified`** | 呼ばれる側が `@observer_peers` の組を消してよい版の通知の関係。`Notified` はその特別な場合（Specs/Observable.lean） |
| **`notify_changed_del`** | changed なら、`notify_observers(*xs)` は残っている組だけを登録した順に呼び、消えた組は飛ばして、false を返す |
| **`quitter_update`** | `Quitter#update(*args)` は `@calls` を増やし、`@out` に引数を足し、`delete_observer(self)` で自分の組を消す（通知の途中でもよい） |
| **`notify_quitter_watchers`** | 先頭の `Quitter` が通知の途中で外れても、後ろの `Watcher` は1つも飛ばさずに通知され、`Watcher` の組だけが残る |

## 主張の変更

凍結した主張は変えていない。既存の定理の主張も変えていない（`notify_changed` はそのまま残し、`notify_changed_del` を足した）。
tests/programs/observable.rb に `Quitter` を足したので、`program_output` の出力の文字列が2行増えた（生成部分）。

## 意味論の範囲

変えていない。テストプログラム tests/programs/observable.rb に、通知の途中で自分を外す観測する側を足した（CRuby・Spinel・意味論が一致）。

## 信頼する基盤

変えていない。
