# select・uniq を break・例外で抜けたあとも Hash に新しいキーを足せる仕様の例（2026-12-09）

## 背景

docs/decisions/2026-12-09-map-select-break.md と docs/decisions/2026-12-09-tmp-write-exc-restore.md で、値を2つ渡す Enumerator の
`map`・`select`・`count`・`uniq` が、利用者のブロックを `break`・例外で抜けたあとも、回しているあいだだけ書き換えた番地 `T`（Hash の
「動いている `each` の数」）が戻る約束（`ChunkStopsETX B X`）を通すようにした。仕様の例は `map`・`count`（`Specs/HashEwoBreakRestore`・
`Specs/HashEwoRaiseRestore`）と `any?`（`Specs/HashEwoPredRaise`）だけで、`select`・`uniq` は次の候補に残していた。

## 決めたこと

意味論も補題も変えず、仕様の例だけを足す（`tests/programs/hash_ewo_select_uniq_restore.rb`・`Specs/HashEwoSelectUniqRestore.lean`）。
どれも `h.each_with_object(k)` の Enumerator を使い、ブロックは負の値に出会ったら `break nil` するか `raise IndexError` する。
そのあとに `h[k] = 0` を実行し、`select`・`uniq` の結果を返す。

- `select_break_add_call`・`select_raise_add_call`: 値が負の組があれば nil、なければ新しい配列を返す。配列の中身は
  `hash_ewo_select_call` と同じく、番地の列 `qs` の中身が順に `[組の配列, k]`、組の配列の番地の列 `rs` の中身が順に値が `k` より
  大きい組 `[k, v]`。`enumr_select_stopsETX` に `hash_ewo_pack_stopsETX` を重ねる。集めた組の配列は Hash の番地より後ろにあるので、
  `h[k] = 0` の書き込みで崩れない（`selected_set_hash`）
- `uniq_break_add_call`・`uniq_raise_add_call`: 値が負の組があれば nil、なければ新しい配列を返す。配列の長さは、キーが `k` より
  大きいかどうかで分けた種類の数（`uniqByL` の長さ）。`enumr_uniq_twoTX` に `hash_ewo_pack_stopsETX` を重ねる
- どの場合も Hash は `k` に 0 を足したもの（`hashInsert`）になり、RuntimeError にならない

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。
