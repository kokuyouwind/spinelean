# 通知の途中の新しい登録で RuntimeError になる Observable と、組を消す count・sum・分解するブロックの仕様（2026-12-18）

docs/decisions/2026-12-18-hash-map-delete-spec.md の続き。意味論は変えず、いまの意味論で次の2つの仕様を証明する。

## 組を消す count・sum と、組を分解するブロックの map（Specs/HashMapDelete.lean）

tests/programs/hash_map_delete.rb に、`pairs` と同じ組を渡して同じ組を消すメソッドを3つ足した。

- `pairs_m(h)`（`h.map { |(k, v)| h.delete(v); [k, v] }`）: 引数が1つのブロックなので、繰り返しが組の新しい配列を渡し、ブロックの
  多重代入（`masgnM_vars_arr`）が `k`・`v` に分ける。ヒープには組ごとに配列が2つ（渡した組と作った組）並ぶ（`pairsHeapM`）。
  返す配列・残る組・ヒープの全体を `pairs` と同じモデル `pairsVisit` で示す（`pairs_m_call`）
- `pair_count(h)`（`h.count { |k, v| h.delete(v); true }`）: `pairs(h)` が出す組の数（`pair_count_call`）
- `pair_sum(h)`（`h.sum { |k, v| h.delete(v); k }`）: `pairs(h)` が出す組のキーの和（`pair_sum_call`）。Spinel モードでは途中の和が
  64 ビットに収まることを前提にする（`sumInts_ints` と同じ）

count と sum は配列を作らないので、ヒープは Hash の組だけが変わる（`pairsHashHeap`）。ブロックの本体の後半（`true`・`k`）だけが違うので、
繰り返しの不変条件は `pairs_count_loop` 1つにまとめ、後半を引数 `tail`（状態を変えず、`k`・`v` から値を作る）にした。
`h.sum { ... }` の形の補題 `sum_hash_key_acc` を HashIterDeleteLemmas.lean に足した（`count_hash_key_acc` と同じ形）。

## 通知の途中の新しい登録（Specs/Observable.lean）

Observable の `notify_observers` は `@observer_peers.each` で観測する側を呼ぶ。呼ばれた観測する側が、まだ登録されていない観測する側を
`add_observer` で足すと、Hash の繰り返しの間の新しいキーの追加なので、CRuby は RuntimeError（can't add a new key into hash during
iteration）で抜ける。意味論もすでに同じ（`hashIterAddError`）なので、その仕様を証明する。

- 観測する側の例 `Recruiter`（`update` で `@subject.add_observer(@recruit)`）を tests/programs/observable.rb に足した
- `notify_recruit`: 組が `pre`・`Recruiter`・`post` の順なら、`pre` には通知済み（`Notified`）、`post` には通知せず、RuntimeError で
  止まる。`@observer_state` は false に戻らず（`changed?` は真のまま）、Hash の組と `each` の数は元に戻る
- 繰り返しの途中で例外で抜ける補題を新しいファイル HashEachRaiseLemmas.lean に置いた（`each_hash_err`。`hashIterO` は例外でも `each` の
  数を戻す）。可変長引数・既定引数のメソッドの本体が例外で止まる `table_call_rest_error`・`table_call_opt_error` も同じファイルに足した

Spinel は RuntimeError を出すが、キーを足してから出す（既存の下書き reports/2026-12-02-hash-each-add-key-kept.md と同じ）。
observable.rb では、抜けた後の観測する側の数を出さず、例外のメッセージ・通知された観測する側・`changed?` だけを出す
（CRuby・Spinel・意味論が一致する）。

## 見送り

- 抜けた後に `post` の観測する側が残っていることの、具体的な `Watcher` の例（`notify_watchers` と組み合わせる）。一般形の
  `notify_recruit` で足りると判断した
