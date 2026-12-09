# Hash の `each` の Enumerator・`each_slice`・`each_cons` でも、`break` で抜けたあとに Hash の番地が戻る（2026-12-09）

## 背景

docs/decisions/2026-12-09-tmp-write-break-restore.md で、`break` で抜けたあとも回しているあいだだけ書き換えた番地 `T` が戻る約束
`ChunkStopsETB` を作り、Hash の `each_with_object` の Enumerator の `%each_pack`（`hash_ewo_pack_stopsETB`）に当てはめた。
Hash の `%each_assoc` を回すほかの呼び出し（ブロックなしの `h.each` の Enumerator、`h.each_slice(n) { ... }`・`h.each_cons(n) { ... }`
と、その Enumerator の `%each_pack`）は `ChunkStopsET` のままで、利用者のブロックが `break` で抜けたあとに Hash の「動いている `each` の数」が
戻っていることを言えなかった。

## 決めたこと

意味論は変えず、補題と仕様の例を足した。

- `chunkStopsETB_fwd`・`chunkStopsETB_layer`（`TmpWriteProtocol.lean`）: 受け渡しの段の `ChunkStopsETB` 版。受け渡しの呼び出しはヒープを
  変えないので `B` もそのまま外に出る。元の `chunkStopsET_fwd`・`chunkStopsET_layer` は `B` が偽の系にした
- `hash_enum_chunkStopsETB`（`HashEnumRevLemmas.lean`）: ブロックなしの `h.each` の Enumerator の `%each_pack`。`hashIterSet_restore` を
  `HashEwoLemmas.lean` からここに移した
- `hash_each_slice_stopsETB`・`hash_each_cons_stopsETB`（`HashSliceConsWiRevLemmas.lean`）: Hash の `each_slice(n) { ... }`・
  `each_cons(n) { ... }`。区切り・窓を組み立てるブロックの補題（`slice_blk_stepBH`・`cons_blk_stepBH`）は変えず、渡す `Q` に
  「`B` のもとで、`break` のときのヒープは `h` から `W`・Hash の番地・新しい番地だけを書き換えたもので、Hash の `each` の数は1つ多い」を
  足して受け渡す。最後の区切り（`n` 個に満たないもの）は Hash を戻したあとに渡すので、そこでの `break` はブロックの約束からそのまま従う
- `hash_slice_enumr_chunkStopsETB`・`hash_cons_enumr_chunkStopsETB`: その Enumerator の `%each_pack`（`chunkStopsETB_layer`）

どれも、元の `B` のない補題を系として残した（主張は同じ）。

### 仕様の例（`tests/programs/hash_slice_break_restore.rb`・`Specs/HashSliceBreakRestore.lean`）

- `slice_count_then_add_call`・`cons_count_then_add_call`: `h.each_slice(n) { |s| break if c >= m; c += 1 }` のあとに `h[k] = 0` を
  実行するメソッドは、`break` で抜けたときも RuntimeError にならず、数えた区切り（窓）の数を返し、Hash は `k` に 0 を足したものになる

## 見送ったこと

- `map`・`select`・`count`・`uniq` の当てはめ: いまの一般の補題（`enumr_count_twoT` など）は利用者のブロックが `break` で抜ける場合を
  扱っていない（ブロックの前提は「値を返すか例外」）。本体も自分では `break` しない。利用者のブロックの `break` を扱う形にしてから
  `ChunkStopsETB` を当てはめる
- 例外で抜けたあとも `T` が戻る形: 次の候補に残す

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 利用者のブロックの `break` を扱う `map`・`select`・`count`・`uniq` と、その `ChunkStopsETB` の当てはめ
- 例外で抜けたときも `T` が戻る形（`rescue` のあとに新しいキーを足す仕様）
- docs/decisions/2026-12-08-hash-slice-cons-direct.md の残り: 内の `break` が値を持つ形、`pairs_each_add_upto` の条件を一般の述語にした形
