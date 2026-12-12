# 配列・Range の each_with_index の Enumerator に each_slice・each_cons を重ねる（2026-12-13）

## 背景

docs/decisions/2026-12-12-hash-ewi-slice-cons.md で、Hash の `each_with_index` の Enumerator に `each_slice(k)`・`each_cons(k)` を
重ねた形を証明した。同じ形の受け手が配列・Range のものは残していた。その記録では「中の値は前もって決まった列なので、これまでの補題で
書ける」と書いたが、これは誤りだった。配列・Range の `each_with_index` の Enumerator も、回すたびに新しい配列 `[x, i]` をヒープの末尾に
作って渡す（`ewiR`）ので、決まった列（`seqR ys`）を前提にした `enumr_each_slice_stopsGEF` には入らない。

## 決めたこと

意味論は変えていない。

- `ewi_pack_stopsE`（値の番地が呼び出しの始まりのヒープより後ろ）と同じ証明で、値の番地がその回の始まりのヒープより後ろにあることを
  言う `ewi_pack_stopsETXM` を `ArrEwiSliceConsLemmas` に置いた。回しているあいだだけ書き換える番地はない（`T` は空）ので、値の関係は
  `ewiR ys M`（`M` はその回の始まりのヒープの長さ）そのもの。`ewi_pack_stopsE` は前のまま残した
- 受け手を配列・Range にした `arr_ewi_pack_stopsETXM`・`range_ewi_pack_stopsETXM` を、`enumr_each_slice_stopsETXM`・
  `enumr_each_cons_stopsETXM` に入れて、`arr_ewi_slice_chunkStopsETX`・`arr_ewi_cons_chunkStopsETX`・`range_ewi_slice_chunkStopsETX`・
  `range_ewi_cons_chunkStopsETX` にした。区切り・窓の `t` 番目の `[x, 番号]` は `heldArrEwi_at`・`heldArrEwiC_at` で取り出す
- 仕様は tests/programs/arr_range_ewi_slice_cons.rb（`Specs/ArrRangeEwiSliceCons`）に書いた。Range の意味論に触れる並行の作業と
  ぶつからないよう、Range の仕様は1つだけにした

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `arr_ewi_slice_any_call` | `xs.each_with_index.each_slice(k).any? { \|s\| break nil if s[0][0] < t; s[0][0] > s[0][1] }` | `breakPredVal`（最初の値が番号より大きい区切り、`t` より小さい値の区切りが先なら nil） |
| `arr_ewi_slice_find_call` | `xs.each_with_index.each_slice(k).find { \|s\| break nil if s[0][0] < 0; s[0][0] > t }` | nil か、見つけた区切り（`ArrEwiWinAt`。`j` 番目は `[xs[i * k + j], i * k + j]`） |
| `arr_ewi_cons_count_up_call` | `xs.each_with_index.each_cons(k).count { \|s\| break -1 if s[1][0] < 0; s[0][0] < s[1][0] }` | `breakCntVal`（2番目の値が最初の値より大きい窓の数） |
| `range_ewi_cons_index_call` | `(lo..up).each_with_index.each_cons(k).find_index { \|s\| break nil if s[1][1] > t; s[1][0] == u }` | `breakIdxVal`（2番目の番号が `t` を越える窓が先なら nil） |

固定した版の Spinel は配列・Range の `each_with_index.each_slice(k)`・`each_cons(k)` もコンパイルで断る（`unsupported call`）ので、
テストプログラムには `# spinel-refuses:` をつけ、CRuby と意味論だけで比べる。CRuby と意味論の出力は一致した。

## 残したこと

- 区切り・窓の中身をブロックが書き換える形（`s[0] << x` など）。`hWt`（ブロックが書き換えるのは呼び出しより前の番地だけ）を外す
  一般化が要る。書き換えてよい番地を「渡された区切り・窓の配列」に広げると、組み立てかけの区切りの配列（`%r`）と区別する約束が要る
- Range の `each_with_index.each_slice(k)` の仕様（補題 `range_ewi_slice_chunkStopsETX` はある）
