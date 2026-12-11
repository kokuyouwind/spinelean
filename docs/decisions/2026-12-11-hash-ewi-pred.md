# Hash の each_with_index・each.with_index(o) の Enumerator の count・find_index・any?（2026-12-11）

## 背景

docs/decisions/2026-12-11-hash-ewi-ewo-find-pairs.md で、ブロックなしの `h.each_with_index` の Enumerator の約束
（`hash_ewi_pack_stopsETXI`・`hash_ewi_pack_stopsETX`）と、`h.each.with_index(o)` の約束（`hash_wi_chunkStopsETX`）を足し、`find` の
仕様を書いた。次の候補に「`hash_ewi_pack_stopsETXI` を `count`・`any?`・`find_index` に当てはめる」を残していた。

## 決めたこと

意味論も補題のファイルも変えない。新しい Ruby のファイル tests/programs/hash_ewi_pred.rb と `Specs/HashEwiPred.lean` に、6つの仕様を
書く。どれも既存の受け側（値を2つに分けてブロックに渡す `enumr_count_twoTX`・`enumr_find_index_twoTXB`・`enumr_pred_twoTX`）に、
前の段で足した `%each_pack` の約束をそのまま重ねるだけで書けた。

- `h.each_with_index` の `count`・`find_index`（`hash_ewi_pack_stopsETX`）
- `h.each_with_index.any?` のブロックが、回している最中の受け手の Hash にまだないキーを足そうとして RuntimeError になる形
  （`hash_ewi_pack_stopsETXI`。値を渡すときに Hash の動いている `each` の数が 0 でないこと（`HashIterAt`）を使う。
  `rescue` したあとは数が戻っているので、同じキーを足せる）
- `h.each.with_index(o)` の `count`・`find_index`・`any?`（`hash_wi_chunkStopsETX`）

値はリストの関数で言う。数は `ps.zipIdx.countP`、位置は `ps.zipIdx.find?` の番号（`idxVal`）、あるかどうかは `ps.zipIdx.any`。
キーを足そうとする `any?` は、最初に止まる組（負か番号と等しい）で nil・true・false が決まる（`anyAddVal`）。

## Spinel との差

`ewi_any_add` は、回している最中に新しいキーを足すと Spinel だけ例外にならない既知の差（下書き hash-map-add-key、T10）で値が変わる
（CRuby・意味論は nil、Spinel は true）。新しい下書きは足さない。

## 次の候補

- ブロックが Hash を書き換える `h.each_with_index` の Enumerator（`ChunkStopsETXS` 版の `hash_ewi_pack`）
- `h.each_with_index` の `all?`・`none?`、`break` で抜ける形
