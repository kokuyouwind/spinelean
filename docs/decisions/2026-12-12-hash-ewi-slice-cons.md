# Hash の each_with_index の Enumerator に each_slice・each_cons を重ねる（2026-12-12）

## 背景

docs/decisions/2026-12-12-enumr-slice-fresh.md と docs/decisions/2026-12-12-enumr-cons-fresh.md で、中の Enumerator が回すたびに新しい
配列を作って渡す形（`ChunkStopsETXM`）に `each_slice(n)`・`each_cons(n)` を重ねる補題を作り、`h.each_with_object(m)` に当てはめた。
同じ形の `h.each_with_index.each_slice(k)`・`each_cons(k)` は残していた。また、窓の最初の組でなく後ろの組（`s[1]` など）を読む仕様も
まだなかった。

## 決めたこと

意味論は変えていない。

- Hash の `each_with_index` の Enumerator の `%each_pack` の約束を `hash_ewi_pack_stopsETXIM`（`HashEwiPackLemmas`）に強めた。渡す2つの
  配列（`[組の配列, i]` と組の配列）が、その回の始まりのヒープより後ろにあることを `ChunkStopsETXM` で言う。`each_with_object` の
  `hash_ewo_pack_stopsETXIM` と同じ書き換えで、これまでの `hash_ewi_pack_stopsETXI` はその系（`hashEwiR_le`）として残した
- `HashEwiSliceConsLemmas` に、`enumr_each_slice_stopsETXM`・`enumr_each_cons_stopsETXM` に当てはめた
  `hash_ewi_slice_chunkStopsETX`・`hash_ewi_cons_chunkStopsETX` と、区切り・窓の `t` 番目の `[組の配列, 番号]` を取り出す
  `heldEwi_at`・`heldEwiC_at` を置いた（`hashEwiR_stab` は `hashEwoR_stab` の写し）
- 仕様は tests/programs/hash_ewi_slice_cons.rb（`Specs/HashEwiSliceCons`）に書いた。`each_cons` の2つは窓の2番目の組（`s[1]`）の
  値と番号を読む。`heldEwiC_at` を `t := 1` で使い、前提は `2 ≤ k`

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `hash_ewi_slice_any_call` | `h.each_with_index.each_slice(k).any? { \|s\| break nil if s[0][0][1] < t; s[0][0][1] > s[0][1] }` | `breakPredVal`（最初の値が番号より大きい区切り、`t` より小さい値の区切りが先なら nil） |
| `hash_ewi_slice_find_call` | `h.each_with_index.each_slice(k).find { \|s\| break nil if s[0][0][1] < 0; s[0][0][1] > t }` | nil か、見つけた区切り（`HashEwiWinAt`。`j` 番目は `[h の i * k + j 番目の組, i * k + j]`） |
| `hash_ewi_cons_count_up_call` | `h.each_with_index.each_cons(k).count { \|s\| break -1 if s[1][0][1] < 0; s[0][0][1] < s[1][0][1] }` | `breakCntVal`（2番目の値が最初の値より大きい窓の数） |
| `hash_ewi_cons_index_call` | `h.each_with_index.each_cons(k).find_index { \|s\| break nil if s[1][1] > t; s[1][0][1] == u }` | `breakIdxVal`（2番目の番号が `t` を越える窓が先なら nil） |

固定した版の Spinel は `h.each_with_index.each_slice(k)`・`each_cons(k)` をコンパイルで断る（`unsupported call`）ので、
テストプログラムには `# spinel-refuses:` をつけ、CRuby と意味論だけで比べる。CRuby と意味論の出力は一致した。

## 残したこと

- 区切り・窓の中身をブロックが書き換える形（`s[0] << x` など）。区切り・窓の配列は呼び出しより後ろの新しい配列なので、`W` に入れる
  には `hWt`（呼び出しより前の番地だけ）を外す一般化が要る
- Range・配列の `each_with_index` の Enumerator に重ねた同じ形（中の値は前もって決まった列なので、これまでの補題で書ける）
