# Observable の通知の途中で呼ぶメソッドを書き換える形の仕様（2026-12-17）

docs/decisions/2026-12-17-observer-unsubscribe.md の続き。前の段階で、呼ばれる側が `@observer_peers` の組を消してよい版の
関係 `NotifiedD` と定理 `notify_changed_del` を足した。通知を受けた観測する側が `add_observer(o, :g)` で、登録済みの観測する側の
呼ぶメソッドを書き換える形（`Hash#[]=` で既にあるキーの値を変える）を、仕様の定理で書けるようにする。

## 判断

- 意味論は変えない。`each` の間の `Hash#[]=` は、既にあるキーなら値を書き換え、新しいキーなら RuntimeError（CRuby と同じ）で、
  意味論にもう入っている。繰り返しの `i` 回目は、組の数が変わっていなければいまの組の `i` 番目、減っていれば始めたときの
  `i` 番目のキーでいまの組を探すので、どちらでも「始めたときの `i` 番目のキーの、いまの値」を渡す
- 繰り返しの補題は、組そのものではなくキーで追う形 `each_hash_key_inv`（HashEachDeleteLemmas.lean）にした。不変条件は
  「いまの組のキーの並びが、始めたときのキーの並びの部分列」で、組を消すのも値を書き換えるのもこれを保つ。前の段階の
  `each_hash_del_inv`（組の部分列）はこの系にし、組で追う補題（`hashSkipW_mem`・`hashSkipW_not_mem`・`blockLoop_hash_del_inv`）は
  キーで追う補題（`hashSkipW_key_mem`・`hashSkipW_key_not_mem`・`blockLoop_hash_key_inv`）に置き換えた（どれも強い形）
- 関係 `NotifiedM`: 始めたときのキーの並びを前から見て、キーがいまの Hash にあれば、そのときの値のメソッドを呼び
  （`cons`。呼んだ後のキーの並びは呼ぶ前の部分列）、なければ飛ばす（`skip`）。`NotifiedD` は `NotifiedM` の特別な場合
  （`NotifiedD.toM`）なので、`notify_changed_del` は `notify_changed_mut` の系にした（主張は同じ）。`notify_changed` は
  キーが重ならない前提が要らない分使いやすいので、そのまま残す
- `add_observer_ins`: `add_observer(o, :f)` は `@observer_peers[o] = :f`（`hashInsert`）。通知の途中では登録済みのときだけ。
  `add_observer_new`・`add_body_peers` はその系にした（主張は同じ）
- 例: tests/programs/observable.rb に、通知を受けると `@subject.add_observer(@target, :deliver)` で後ろの観測する側の呼ぶメソッドを
  変える `Switcher` を足した。仕様 `notify_switcher_watcher` は、先頭の `Switcher` が書き換えた後、後ろの `Watcher` には
  `update` ではなく `deliver` が届くこと（CRuby・Spinel・意味論が一致）
- tests/programs/observable.rb が大きくなり、全体の出力の定理（両モードの `decide +kernel`）が Lean の既定の上限
  （maxHeartbeats 200000）を超えた。モードごとには通る。harness/targets.txt の3列目に `heartbeats=N` を書けるようにし、
  `bin/spinelean` が生成部分の定理の前に `set_option maxHeartbeats N in` を置く。observable.rb は 400000 にした

## まだやっていないこと

- `map` など値を集める繰り返しで、まだ渡していない組を消す形（意味論の対象外のまま）
- 通知の途中で新しい観測する側を `add_observer` する形（CRuby は RuntimeError。意味論も `hashIterAddError` を返すので、
  例外で抜ける仕様の定理が書ける）
