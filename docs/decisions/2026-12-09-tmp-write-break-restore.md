# `break` で抜けたあとも、回しているあいだだけ書き換えた番地が戻る約束（2026-12-09）

## 背景

docs/decisions/2026-12-08-hash-tmp-write.md で、回しているあいだだけ書き換えて戻す番地 `T` つきの約束 `ChunkStopsET` を作った。
Hash の `each`（`%each_assoc`）は、回し始める前に Hash の「動いている `each` の数」を1つ増やし、`break`・例外で抜けても1つ減らす
（`hashIterSet`。CRuby の `hash_foreach_ensure`）。ところが `ChunkStopsET` は、正常に終わったときのヒープが `T` を戻していることしか
約束していない。`break` で抜けたときの性質 `Q` は `T` の書き換えで崩れないことを求めるだけなので、`break` のあとに `T` が戻ったかは
言えなかった。

そのため、docs/decisions/2026-12-09-hash-ewo-map-pred.md の `enumr_pred_twoT`（値を2つ渡す Enumerator の `any?`・`all?`・`none?`）は、
途中で止まったときのヒープを「`h` から `W0` と `TW` の番地を書き換えたもの」としか言えなかった。Hash の `each_with_object` の
Enumerator の `any?` が途中で止まったあとに、Hash の「動いている `each` の数」が 0 に戻っていて新しいキーを足せることを証明できなかった。

## 決めたこと

意味論は変えず、約束と補題と仕様の例を足した。

### 約束 `ChunkStopsETB B W T run P h n R`（`TmpWriteProtocol.lean`）

`ChunkStopsET` に命題 `B` を足した形。`B` が成り立つなら、

- 呼ぶ側は、ブロックが `break` で抜けるときも、受けたヒープから `W` の番地だけを書き換えることを約束する
- 呼ばれる側は、`break` で止まったときのヒープが `h` から `W` の番地だけを書き換えたもの（`T` は戻っている）であることを約束する

`B` が偽なら `ChunkStopsET` と同じ（`chunkStopsET_of_B`・`chunkStopsETB_of_ET`）。`B` を約束の引数にしたのは、ブロックが `break` で
抜けるときのヒープを言えない呼ぶ側（利用者のブロックの `break` をそのまま外へ出す `map` など）も同じ補題を使えるようにするため。
呼ばれる側の補題は、どの `B` についても証明する。

例外で抜けたときに `T` が戻ることは、今回は約束に入れていない（`any?` などの例外は利用者のブロックから来て、そのヒープを言えない）。

### 補題

- `hash_ewo_pack_stopsETB`（`HashEwoLemmas.lean`）: Hash の `each_with_object(g)` の Enumerator の `%each_pack` は、どの `B` についても
  `ChunkStopsETB`。`break` で止まったとき、ブロックが `W` だけを書き換えていれば Hash の番地の中身は呼び出しの前と同じ
  （`hashIterSet_restore`）。元の `hash_ewo_pack_stopsET` は `B` が偽の系
- `enumr_pred_twoTB`（`EnumrTwoPredLemmas.lean`）: `%each_pack` が `ChunkStopsETB B` なら、途中で止まったときのヒープは、`B` のもとで
  `h` から `W0` だけを書き換えたもの。`any?` などの本体の `break` は、利用者のブロックが `W0` だけを書き換えたあとに出るので、呼ぶ側の
  約束を満たす。元の `enumr_pred_twoT` は `B` が偽の系

### 仕様の例（`tests/programs/hash_ewo_any_restore.rb`・`Specs/HashEwoAnyRestore.lean`）

- `any_then_add_call`: `h.each_with_object(k).any? { |kv, m| kv[1] > m }` のあとに `h[k] = 0` を足すメソッドは、途中で止まったときも
  RuntimeError にならず、`any?` の値を返し、Hash は `k` に 0 を足したものになる

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- `ChunkStopsETB` を Hash の `each`・`each_slice`・`each_cons` の `%each_pack` と、`map`・`select`・`count`・`uniq` の当てはめにも
- 例外で抜けたときも `T` が戻る形（`rescue` のあとに新しいキーを足す仕様）
- docs/decisions/2026-12-08-hash-slice-cons-direct.md の残り: 内の `break` が値を持つ形、`pairs_each_add_upto` の条件を一般の述語にした形
