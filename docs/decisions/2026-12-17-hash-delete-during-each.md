# 繰り返しの間の Hash#delete と Observable の登録・削除の仕様（2026-12-17）

docs/decisions/2026-12-16-rest-setter.md の続き。Observable（Spinel の packages/observer）の `add_observer` の既定引数と最初の登録、
`delete_observer`、観測する側を具体的なクラスにした通知の仕様を証明し、通知の途中で `delete_observer` する形を読めるように、
Hash の `each` の間の `delete` を意味論に入れた。

## CRuby の挙動（CRuby 4.0.4 で確認）

- `each`（と `delete_if`・`select!` などの書き換えの繰り返し）の間に `delete` しても例外にならない。CRuby の st_table は消した組に
  印をつけるだけで、繰り返しは印のついた組を飛ばして続ける
- だから、まだ渡していない組を消すと、その組は渡されない。いま渡している組を消しても、次の組に進む
- 消したキーを同じ繰り返しの間に足し直すのは「新しいキーを足す」ことなので RuntimeError（can't add a new key into hash during iteration）
- `map` などの値を集める繰り返しでも同じく飛ばす（集めた配列が短くなる）

## 意味論（Eval.lean）

- `Hash#delete`（キーが値・String・Set・オブジェクトのどれでも）の「`each` の間は対象外」をやめ、いつも組を消す
- 繰り返しの `i` 回目（`hashIterO` が `W` に渡す `[.int i]`）を `hashSkipW` が決め直す。`hashSkipArg` は、いまの組の数が
  繰り返しを始めたときの組 `es₀` の数と同じなら（繰り返しの間は新しいキーを足せないので、何も消えていない）そのまま `i`、
  減っていれば `es₀` の `i` 番目のキーをいまの組から探してその位置、見つからなければ（消えた組は）飛ばす
- 飛ばすのは `each`（`hashEachO`）と `select!`・`filter!`・`keep_if`・`reject!`・`delete_if`（`hashKeepBangO`）だけ
  （`hashIterO` の引数 `skipOk`）。`map`・`select`・`sum`・`%each_assoc`（Enumerable の本体）などは、飛ばすと集めた値の数が
  変わるので、消えた組に来たら意味論の対象外のまま（既定は `skipOk := false`）。もう渡した組を消すだけなら対象外にならない
- `hashKeepBangO` は、前は「消した数だけ位置をずらす」（`hashKeepEntry?`）で数えていたが、ブロックの中の `delete` と区別できないので、
  ほかの繰り返しと同じく `hashSkipW` で位置を探し直し、ブロックの後に組を消すのはキーで消す形（`hashKeepPost`）にした。
  ブロックが自分でその組を消していれば何もしない（CRuby の `ST_DELETE` も消えた組には何もしない）
- 組が消えないプログラムでは、`hashSkipW` はいつも `W` をそのまま呼ぶ（`hashSkipW_same`）ので、意味は前と同じ

## 証明への影響

`hashIterO` を開く補題は、組の数が始めたときと同じことを使って `hashSkipW` を外す。不変条件で Hash の組そのもの（`hashGet = some (es, ..)`）を
保つ補題はそのまま通り、組の値が変わりうる形（`blockLoop_assoc_mut`・`each_assoc_mut`・`blockLoop_assoc_dyn`・`each_assoc_dyn`・
`hash_each_slice_mutL`・`hash_each_cons_mut`・`hash_uniq_blk_*`・`hash_group_by_blk_*`）は、読む組についての前提に「組の数が同じ」を足した
（どれも凍結した主張ではない補題で、使う側はみな組の数を変えない）。

## Observable の仕様（Specs/Observable.lean）

- `add_observer_default`: `add_observer(o)` は `func` に既定値 `:update` を入れて登録する（`table_call_opt`: 既定引数を省いた呼び出し）
- `add_observer_first`: `@observer_peers` がまだなければ、新しい Hash を作って組 `(o, :f)` だけを持たせる
- `delete_observer_some`・`delete_observer_none`: 登録されていれば組を消して名前を返す（通知の途中でもよい）、なければ nil で何もしない
- `watcher_update`・`notified_watchers`・`notify_watchers`: 観測する側を `Watcher`（`update(*args)` で `@count` を増やし `@out` に
  `[@name, args]` を足す）にしたとき、`Notified` が成り立ち、`notify_observers(*xs)` は登録した順に `update` を1回ずつ送る

通知の途中で `delete_observer` する形は、tests/programs/spinel_bug_hash_delete_during_each.rb で CRuby と意味論の一致を差分テストで確かめる
（仕様の定理はまだ。`Notified` は呼ばれる側が Hash を変えない前提）。

## Spinel

Spinel 2026.10.25 は組を詰めるので、いまの組を消すと次の組を飛ばし、Observable の通知の途中で自分を外すと次の観測する側に
通知しない。消したキーを足し直しても RuntimeError にならない。報告候補の下書き reports/2026-12-17-hash-delete-during-each.md。
