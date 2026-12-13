# 配列・Range の `each_with_index` に重ねた `each_cons`・`each_slice` で、ブロックが窓・区切りを書き換える（2026-12-13）

## 背景

docs/decisions/2026-12-13-enumr-cons-mutate.md で、窓の配列をブロックが書き換えてよい `each_cons` の約束
（`enumr_each_cons_stopsETXSG`、回ごとの約束 `consSR`、値の関係に求める `hloc`）を作り、`h.each_with_object(g).each_cons(n)` に当てはめた。
配列・Range の `each_with_index` に `each_cons` を重ねた形（`arr_ewi_cons_chunkStopsETX`・`range_ewi_cons_chunkStopsETX`）は、利用者の
ブロックが書き換えてよい番地を呼び出しより前に限ったまま（`hWt`）だった。`each_slice` の形は段階260 で `hWt` を外したが、区切りを
書き換える仕様はまだ書いていなかった。

## 決めたこと

意味論は変えていない。

- 配列・Range の `each_with_index` の Enumerator が渡す値の関係 `ewiR ys M` は、渡す `[値, 番号]` の配列の番地（`M` 以上）だけで決まる
  （`ewiR_loc`）。これが `enumr_each_cons_stopsETXSG` の `hloc` になる
- `arr_ewi_cons_chunkStopsETXSG`・`range_ewi_cons_chunkStopsETXSG`（新しい `ArrEwiConsMutateLemmas`）は、`xs.each_with_index.each_cons(n)`・
  `(lo..up).each_with_index.each_cons(n)` の Enumerator の `%each_pack` を `ChunkStopsETXSG`（`SR` は `consSR`、窓の関係は `heldConsLR`）で言う。
  既存の `ChunkStopsETX` 版は残す
- 窓の中の `[値, 番号]` の配列は次の窓と同じものなので、書き換えない（`consSR` の外）。区切りの中の `[値, 番号]` は回すたびに作るので、
  書き換えてよい
- 仕様は tests/programs/arr_range_ewi_mutate.rb（`Specs/ArrRangeEwiMutate`）。CRuby と意味論で一致する。固定した版の Spinel は、
  配列・Range の `each_with_index` の Enumerator に `each_slice`・`each_cons` を重ねた呼び出しを受けつけない（`spinel-refuses`。
  tests/programs/arr_range_ewi_slice_cons.rb と同じ）

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `arr_ewi_cons_last_any_call` | `xs.each_with_index.each_cons(k).any? { \|s\| break nil if s[0][0] < 0; s[0] = s.last; s[0][0] > t }` | `breakPredVal`（最後の値が `t` より大きい窓、最初の値が負の窓が先なら nil） |
| `range_ewi_cons_dup_count_call` | `(lo..up).each_with_index.each_cons(k).count { \|s\| s << s[0]; s.last[0] > t }` | 最初の値が `t` より大きい窓の数 |
| `arr_ewi_slice_double_count_call` | `xs.each_with_index.each_slice(k).count { \|s\| s[0][0] = s[0][0] * 2; s[0][0] > t }` | 最初の値の2倍が `t` より大きい区切りの数（元の配列は変わらない） |
| `range_ewi_slice_last_index_call` | `(lo..up).each_with_index.each_slice(k).find_index { \|s\| break nil if s[0][1] > t; s[0] = s.last; s[0][0] == u }` | `breakIdxVal`（最後の値が `u` の区切り、最初の番号が `t` より大きい区切りが先なら nil） |

## 残したこと

- 窓の中の値の配列をブロックが書き換える形（`s[0][0] = x` を `each_cons` で）。次の窓の値が変わるので、値の関係を回ごとに書き換えながら
  持ち越す約束が要る
- Hash の `each_with_index` に `each_cons` を重ねた形への当てはめ（`hloc` を示せば同じ補題が使える）
