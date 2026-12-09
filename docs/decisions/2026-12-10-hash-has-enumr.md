# Hash の each・each_with_object・each_slice・each_cons の Enumerator が、渡すときに受け手の Hash の中身も約束する形（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-slice-cons-lookup-push.md で、ブロックつきの Hash の `each_slice`・`each_cons` の約束に `HashHas`
（受け手の Hash の組と既定値が変わっていないこと）を足し、ブロックの中で `h[k]` を読めるようにした。次の候補として、同じことを
「回しているあいだだけ Hash の番地を書き換える」ほかの約束（`T` つきの `ChunkStopsETX`）にも足すことを挙げていた。

`T` つきの約束を持つ Hash の補題は、ブロックつきの `each_slice`・`each_cons` のほかに、ブロックなしの Enumerator の `%each_pack` の4つ:

- `hash_enum_chunkStopsETX`: `h.each`（`%each_assoc`）の Enumerator
- `hash_ewo_pack_stopsETX`: `h.each_with_object(g)` の Enumerator
- `hash_slice_enumr_chunkStopsETX`・`hash_cons_enumr_chunkStopsETX`: `h.each_slice(n)`・`h.each_cons(n)` の Enumerator

これらは `map`・`select`・`count` などの Enumerator のメソッドの補題（`enumr_map_stopsE_TX` など）に重ねて使う。どれも渡す値の関係
（`assocR`・`hashEwoR`・`assocSliceR`・`assocConsR`）しか言わないので、利用者のブロックは受け手の Hash を読めなかった。

ブロックつきの `h.each { ... }` そのもの（`each_assoc_stops`）は、利用者が不変条件 `I` に Hash の中身（`hashGet`）を入れて使うので、
足すものはない。`each_with_index` はブロックなしの `h.each` の Enumerator の上に作るので、上の `hash_enum_chunkStopsETX` で足りる。

## 決めたこと

意味論は変えず、補題の約束を強めた。

- `HashHas` を HashSliceConsWiRevLemmas.lean から、先に読み込まれる HashEnumRevLemmas.lean に移した（定義は変えていない）
- `hash_enum_chunkStopsETXH`・`hash_ewo_pack_stopsETXH`: 元の証明の、ブロックに値を渡すところで `HashHas` も渡す（回しているあいだは
  数が `m + 1` の Hash で、組と既定値は元のまま）。元の `*_ETX` は `chunkStopsETX_mono_R` で主張を変えずに系にした
- `hash_slice_enumr_chunkStopsETXH`・`hash_cons_enumr_chunkStopsETXH`: 受け渡しの段（`chunkStopsETX_layer`）に、段階178 の
  `hash_each_slice_stopsETXH`・`hash_each_cons_stopsETXH` を渡すだけ。元の `*_ETX` は同じく系
- それぞれ `break`・例外のあとの性質を使わない `*_ETH`（`B`・`X` が偽）も足した

仕様の例は `tests/programs/hash_enumr_lookup_map.rb` の3つ。どれも `map` のブロックで、回している最中の受け手の Hash を引く。

- `each_map_lookup(h)`: `h.each.map { |kv| h[kv[0]] }` は組の値を順に並べた配列
- `slice_map_lookup(h, n)`: `h.each_slice(n).map { |s| h[s[0][0]] }` は区切りごとの最初の組の値を並べた配列
- `ewo_map_lookup(h, o)`: `h.each_with_object(o).map { |kv, m| h[kv[0]] > m }` は組ごとに値が `o` より大きいかを並べた配列

キーが重ならない前提（`(es.map Prod.fst).Nodup`）は段階178 と同じ（`lookup_nodup` を使う）。`each_cons` の Enumerator の仕様の例は、
`each_slice` と同じ形なので足していない。

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 外のブロックの書き換えを `Hash#[]=` などにした形（別の Hash に書く）
- `HashHas` を使って、`select`・`count` など `map` 以外の Enumerator のメソッドのブロックでも受け手の Hash を読む仕様
