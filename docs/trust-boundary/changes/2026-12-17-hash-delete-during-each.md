# 段階288: 繰り返しの間の Hash#delete と Observable の登録・削除

docs/decisions/2026-12-17-hash-delete-during-each.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`hashSkipArg_same`**・**`hashSkipW_same`** | Hash の組の数が繰り返しを始めたときと同じなら、`hashSkipW` は渡された `W` をそのまま呼ぶ（HashLemmas.lean） |
| **`hashSkipW_congr`**・**`hashSkipW_eventually`** | fuel を増やしても `hashSkipW` の結果が変わらないこと（DenoteProof.lean） |
| **`table_call_opt`** | 既定引数を省いた呼び出しは、既定値を補った本体（`withDefaults`）を実行する（RestLemmas.lean） |
| **`hashObjKeyOk_set`** | フィールドの書き換えでオブジェクトをキーにできる条件が保たれる（RestLemmas.lean） |
| **`add_observer_default`**・**`add_observer_first`** | `add_observer(o)` は `func = :update` で登録し、`@observer_peers` がなければ新しい Hash を作って1組だけ入れる（Specs/Observable.lean、tests/programs/observable.rb） |
| **`delete_observer_some`**・**`delete_observer_none`** | 登録された観測する側の組を消して値を返す（`each` の途中でもよい）／`@observer_peers` がなければ nil で何もしない |
| **`watcher_update`**・**`notified_watchers`**・**`notify_watchers`** | 観測する側を `Watcher` にした例。`Watcher` だけを登録した Hash への `notify_observers(*xs)` は、登録した順に `update(*xs)` を1回ずつ送り（`watchersRun`）、false を返す |

## 主張の変更

凍結した主張は変えていない。`hashIterO` が `hashSkipW` を通すようになったので、組の値が変わりうる繰り返しの補題の
「読む組」の前提に「組の数が呼び出しの前と同じ」を足した（`es'.length = F.length` など）:

- `blockLoop_assoc_mut`・`each_assoc_mut`（RangeHashFindLemmas）、`blockLoop_assoc_dyn`・`each_assoc_dyn`（HashEwoMutLemmas）
- `hash_each_slice_mutL`・`hash_each_cons_mut`（HashSliceConsWiRevLemmas）、`hash_each_slice_mut`（HashSliceMutLemmas）
- `hash_uniq_blk_end`・`hash_uniq_blk_mut_inv`（UniqEnumLemmas）、`hash_group_by_blk_end`・`hash_group_by_blk_mut_inv`（GroupHashLemmas）
- `blockLoop_hash_inv`（HashLemmas）・`blockLoop_hash_pure`（EnumLemmas）・`blockLoop_assoc_stops` は、飛ばすかどうかの引数 `b` で一般化した

前提を足した補題を使う側（Specs と HashSliceConsRewriteLemmas）は、どれも組の数を変えないので、不変条件から示している。
意味論が変わったので前の主張とは比べられないが、組が消えないプログラムでは前と同じ意味（`hashSkipW_same`）。

## 意味論の範囲

- `Hash#delete` は `each` などの繰り返しの間でも組を消す（前は意味論の対象外）
- 消えた組は `each`・`select!`・`filter!`・`keep_if`・`reject!`・`delete_if` では飛ばす。`map`・`select` など値を集める繰り返しで
  まだ渡していない組を消すと、意味論の対象外
- `select!` などがブロックの後に組を消すのは、位置でなくキーで消す（`hashKeepPost`）
- テストプログラム: tests/programs/spinel_bug_hash_delete_during_each.rb（CRuby と意味論が一致、Spinel とは違う）
