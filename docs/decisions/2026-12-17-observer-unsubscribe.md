# Observable の通知の途中で観測する側を外す形の仕様（2026-12-17）

docs/decisions/2026-12-17-hash-delete-during-each.md の続き。前の段階で `each` の間の `Hash#delete` を意味論に入れたが、
`notify_observers` の仕様（`notify_changed`）は「呼ばれる側は `@observer_peers` を変えない」前提の関係 `Notified` だけだった。
通知を受けた観測する側が `delete_observer` で自分や他の観測する側を外す形を、仕様の定理で書けるようにする。

## 判断

- 意味論は変えない。証明の側に、組が消えてよい繰り返しの補題と、組が消えてよい版の関係を足す
- 繰り返しの補題 `each_hash_del_inv`（HashEachDeleteLemmas.lean）: いまの組が、繰り返しを始めたときの組 `es₀` の部分列
  （`List.Sublist`）であることを不変条件に入れる。繰り返しの間は新しいキーを足せず、`delete` は組を消すだけなので、どの時点の組も
  `es₀` の部分列になる。`es₀` のキーが重ならなければ、`i` 回目は「`es₀` の `i` 番目の組がまだ残っていればそれを渡し、消えていれば
  飛ばす」と言える（`hashSkipW_mem`・`hashSkipW_not_mem`）。キーが重ならないことは Hash の組ではいつも成り立つが、意味論の
  ヒープはそれを型で持たないので、定理の前提にした
- 関係 `NotifiedD`: 始めたときの組を前から見て、いまの Hash に残っている組は呼び（`cons`。呼んだ後の組は呼ぶ前の組の部分列）、
  消えた組は飛ばす（`skip`）。`Notified` は `NotifiedD` の特別な場合（`NotifiedD.of_notified`）なので、`notify_changed` は
  そのまま残す（キーが重ならない前提が要らない分、使いやすい）
- 例: tests/programs/observable.rb に、通知を受けると `@subject.delete_observer(self)` で自分を外す `Quitter` を足した。
  仕様 `notify_quitter_watchers` は、先頭の `Quitter` が通知の途中で外れても、後ろの `Watcher` を1つも飛ばさずに通知すること
  （CRuby と同じ。Spinel 2026.10.25 は組を詰めるので次の観測する側を飛ばす）
- `Quitter` は `@calls` を数える（initialize の外でインスタンス変数を書き換えないクラスは Hash のキーにできず、意味論の対象外）
- テストプログラムでは `Quitter` を最後に登録した（自分を外しても飛ばす組がないので、Spinel とも一致する）。途中の組を外す形の
  差分は tests/programs/spinel_bug_hash_delete_during_each.rb が見る

## まだやっていないこと

- `map` など値を集める繰り返しで、まだ渡していない組を消す形（意味論の対象外のまま）
- 呼ばれる側が組の値を書き換える（`add_observer` で同じ観測する側の呼ぶメソッドを変える）形の関係
