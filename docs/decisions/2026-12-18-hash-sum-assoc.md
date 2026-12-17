# 引数が1つのブロックの Hash#sum と、組を分解するブロックで数える・足す仕様（2026-12-18）

docs/decisions/2026-12-18-observer-recruit.md の続き。

## 引数が1つのブロックの Hash#sum を意味論に入れる

docs/decisions/2026-12-12-hash-one-param-block.md では、引数が1つのブロックを渡す Hash の `sum`（`h.sum { |e| ... }`・
`h.sum { |(k, v)| ... }`）を内部のメソッド `%sum_assoc` に替えて意味論の対象外にしていた。組の配列を渡す `%map_assoc`・`%count_assoc` は
`hashBangSendO` にあり、`sum` が使う `blockSumO` に要る Integer のモードが `hashBangSendO` まで渡っていなかったため。

- `stepMoreO` と `hashBangSendO` に Integer のモード `mode` を引数として足し、`blockSendO` から渡す
- `hashBangSendO` に `%sum_assoc`（引数なしと初期値1つ）を足す。中身は2つの引数のブロックの `sum` と同じで、組の渡し方だけ
  `hashAssocBlk`（組の新しい配列 `[k, v]` を1つ渡す）にする。初期値つきは `blockSumInitO`（`sum` と同じ）
- 引数が2つ以上の `%sum_assoc` は、ほかの名前と同じく `strValBlockO` の最後で対象外になる
- `blockSendO` に直接場合を足すと、`DenoteProof.lean` の `blockSendO_congr`・`blockSendO_eventually` の `split` が heartbeats の上限を
  越えた（ファイルの注にあるとおり）。そのため場合は `hashBangSendO` に置き、モードを引数で渡す形にした

CRuby（Enumerable#sum が `each` を呼び、組の配列を1つ渡す）・Spinel・意味論の出力は、tests/programs/hash_map_delete.rb の
`h.sum { |(k, v)| ... }`・`h.sum(5) { |e| ... }` で一致する。

## 組を分解するブロックで数える・足す（Specs/HashMapDelete.lean）

tests/programs/hash_map_delete.rb に `pair_count_m(h)`（`h.count { |(k, v)| h.delete(v); true }`）と `pair_sum_m(h)`
（`h.sum { |(k, v)| h.delete(v); k }`）を足した。どちらも `pair_count`・`pair_sum` と同じ値を返し、同じ組を消す。違いは、繰り返しが
組の配列を作って渡すので、ヒープの末尾に組ごとに配列が1つ並ぶこと（`pair_keys` と同じ `pairsHeap`）。

- `pairs_m_loop`: `pairs_count_loop` の組の配列を渡す版（`hashAssocBlk`。ブロックの多重代入を `masgnM_vars_arr` で開く）
- `pair_count_m_call`・`pair_sum_m_call`
- 補題 `sum_assoc_hash_key_acc`・`sendBlock_hash_count_assoc`・`sendBlock_hash_sum_assoc`・`blockSendO_count_assoc`・
  `blockSendO_sum_assoc`（HashIterDeleteLemmas.lean）

## 整理

- `hash_delete_int`（Integer のキーの `h.delete(x)`）を Specs/HashMapDelete.lean から HashLemmas.lean に移した

## Recruiter の前を Watcher にした例（Specs/Observable.lean）

`notify_recruit` は、`Recruiter` の前の観測する側に通知した結果を関係 `Notified` の前提で受けていた。その前の観測する側を `Watcher` の並び
にした `notify_recruit_watchers` を足した。前提はすべて通知の前のヒープについて書ける（`Watcher` への通知 `watchersRun` は、並びにない
番地のインスタンス変数の表と、Hash のキーにできるかを変えない: `watchersRun_fields`・`watchersRun_keyOk`）。
