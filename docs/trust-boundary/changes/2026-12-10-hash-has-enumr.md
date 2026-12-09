# Hash の each・each_with_object・each_slice・each_cons の Enumerator が、渡すときに受け手の Hash の中身も約束する形

docs/decisions/2026-12-10-hash-has-enumr.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `HashHas` | 定義は変えず、HashEnumRevLemmas.lean に移した |
| **`hash_enum_chunkStopsETXH`** | `h.each` の Enumerator の `%each_pack` は、組の配列を渡すときに Hash の組と既定値が変わっていないこと（`HashHas`）も約束する。`hash_enum_chunkStopsETX` はその系 |
| **`hash_ewo_pack_stopsETXH`** | `h.each_with_object(g)` の Enumerator の `%each_pack` の同じ形。`hash_ewo_pack_stopsETX` はその系 |
| **`hash_slice_enumr_chunkStopsETXH`**・**`hash_cons_enumr_chunkStopsETXH`** | `h.each_slice(n)`・`h.each_cons(n)` の Enumerator の `%each_pack` の同じ形。`*_chunkStopsETX` はその系 |
| `hash_enum_chunkStopsETH`・`hash_ewo_pack_stopsETH`・`hash_slice_enumr_chunkStopsETH`・`hash_cons_enumr_chunkStopsETH` | 上の4つの `B`・`X` が偽の形（`ChunkStopsET`） |
| **`Specs.HashEnumrLookupMap.each_map_lookup_call`** | `h.each.map { \|kv\| h[kv[0]] }` は組の値を順に並べた新しい配列を返す（キーが重ならない前提）。Hash と出力は変えない |
| **`Specs.HashEnumrLookupMap.slice_map_lookup_call`** | `h.each_slice(n).map { \|s\| h[s[0][0]] }` は区切りごとの最初の組の値を並べた配列（`sliceHeadVals`）を返す |
| **`Specs.HashEnumrLookupMap.ewo_map_lookup_call`** | `h.each_with_object(o).map { \|kv, m\| h[kv[0]] > m }` は組ごとに値が `o` より大きいかを並べた配列（`gtVals`）を返す |

## 主張の変更

凍結した主張は変えていない。`hash_enum_chunkStopsETX`・`hash_ewo_pack_stopsETX`・`hash_slice_enumr_chunkStopsETX`・
`hash_cons_enumr_chunkStopsETX` は主張を変えず、渡す値の関係を強めた `*_ETXH` の系にした（強める変更。既存の主張は系として従う）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_enumr_lookup_map.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
