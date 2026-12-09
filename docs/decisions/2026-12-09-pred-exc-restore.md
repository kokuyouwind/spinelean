# any?・all?・none? と Hash の each_slice・each_cons も、例外で抜けたあとに書き換えた番地が戻る（2026-12-09）

## 背景

docs/decisions/2026-12-09-tmp-write-exc-restore.md で、例外で抜けたあとも回しているあいだだけ書き換えた番地 `T`（Hash の「動いている
`each` の数」）が戻る約束 `ChunkStopsETX B X` を足し、値を2つ渡す Enumerator の `map`・`select`・`count`・`uniq` に通した。
`any?`・`all?`・`none?`（`enumr_pred_twoTB`）と、Hash から直接作った `each_slice`・`each_cons` の Enumerator
（`hash_slice/cons_enumr_chunkStopsETB`）は `break` の `B` までで、例外の場合は次の候補に残していた。

## 決めたこと

意味論は変えず、約束を通す補題を広げた。

- 受け渡しの段 `chunkStopsETX_fwd`・`chunkStopsETX_layer`（`TmpWriteProtocol.lean`）: `chunkStopsETB_fwd`・`chunkStopsETB_layer` の
  `ChunkStopsETX` 版。受け渡しの呼び出しはヒープを変えないので、`X` もそのまま外に出る。`ETB` 版は `X` が偽の系にした
- `enumr_pred_twoTX`（`EnumrTwoPredLemmas.lean`）: `%each_pack` が `ChunkStopsETX B X` なら、利用者のブロックが例外で抜けるとき
  `X` のもとで `W0` だけを書き換えるという前提で、例外で止まったときのヒープも `h` から `W0` だけの書き換え。`enumr_pred_twoTB` は系
- `hash_each_slice_stopsETX`・`hash_each_cons_stopsETX`（`HashSliceConsWiRevLemmas.lean`）: Hash の `each_slice(n) { ... }`・
  `each_cons(n) { ... }`。証明では、区切り・窓を組み立てるブロックに渡す性質 `Qx` に、`break` のときと同じ形で例外のときの
  「Hash の番地以外は `W` だけの書き換えで、数は 1 つ増えたまま」を足し、`%each_assoc` が数を戻したあとに `heapUpd_set_back` を当てる。
  最後の区切り（`each_slice` で `n` 個に満たないもの）は数を戻してから渡すので、利用者のブロックの前提がそのまま使える
- `hash_slice_enumr_chunkStopsETX`・`hash_cons_enumr_chunkStopsETX`: その Enumerator の `%each_pack`（`chunkStopsETX_layer`）。`ETB` 版は系

### 仕様の例（`tests/programs/hash_ewo_pred_raise.rb`・`Specs/HashEwoPredRaise.lean`）

- `any_raise_add_call`: `found = h.each_with_object(k).any? { |kv, m| raise IndexError if kv[1] < 0; kv[1] > m }` を
  `rescue IndexError` で囲み、そのあとに `h[k] = 0` を実行するメソッドは、組を順に見て負か `k` より大きい組がなければ false、最初の
  そのような組が負なら nil、`k` より大きければ true を返し（`anyRaiseVal`）、どの場合も RuntimeError にならず Hash は `k` に 0 を
  足したものになる。`any?` が `break` で止まる場合（`B`）と例外で抜ける場合（`X`）の両方を1つの定理で使う

## 見送ったこと

- `each_slice`・`each_cons` の Enumerator の仕様の例: その Enumerator は値を1つ渡すので、`map` などの本体の補題（値を1つ渡す形）が
  `ChunkStopsETX` を受けるように広げる必要がある。次の候補に残す
- `select`・`uniq` の `break`・例外の仕様の例

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 値を1つ渡す Enumerator の `map`・`select`・`count` などを `ChunkStopsETX` に広げ、Hash の `each_slice`・`each_cons` の Enumerator の
  仕様の例を書く
- `select`・`uniq` の `break`・例外の仕様の例
- docs/decisions/2026-12-08-hash-slice-cons-direct.md の残り
