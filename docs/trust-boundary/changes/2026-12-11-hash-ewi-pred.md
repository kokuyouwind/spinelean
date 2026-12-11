# Hash の each_with_index・each.with_index(o) の Enumerator の count・find_index・any?

docs/decisions/2026-12-11-hash-ewi-pred.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.HashEwiPred.ewi_count_call`** | `h.each_with_index.count { \|kv, i\| kv[1] > i }` は `ps.zipIdx.countP`。Hash は元のまま |
| **`Specs.HashEwiPred.ewi_find_index_call`** | `h.each_with_index.find_index { \|kv, i\| kv[1] > i }` は `ps.zipIdx.find?` の番号、なければ nil |
| **`Specs.HashEwiPred.ewi_any_add_call`** | `h.each_with_index.any?` のブロックがまだないキーを足そうとして RuntimeError になる形。値は `anyAddVal`、Hash は `rescue` のあとに足したキーの分だけ増える（`hash_ewi_pack_stopsETXI` の `HashIterAt` を使う） |
| **`Specs.HashEwiPred.wi_count_call`** | `h.each.with_index(o).count { \|kv, i\| kv[1] == i }` |
| **`Specs.HashEwiPred.wi_find_index_call`** | `h.each.with_index(o).find_index { \|kv, i\| kv[1] < i }` |
| **`Specs.HashEwiPred.wi_any_call`** | `h.each.with_index(o).any? { \|kv, i\| kv[1] == i }` は `ps.zipIdx.any` |

補助に `hashEwiR_get`・`hashWiR_get`（渡される `[[k, v], 番号]` を分ける）、`zipIdx_getElem?`、`hashLookup_intEntries_none`。
`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

変えていない。凍結した主張も既存の補題・仕様の主張もそのまま。

## 意味論の範囲

意味論は変えていない。テストプログラム tests/programs/hash_ewi_pred.rb を足した（CRuby と意味論は一致する。Spinel は `ewi_any_add` の
1件だけ既知の差 hash-map-add-key で違う。`# spinel-bug:` 注釈つき）。
