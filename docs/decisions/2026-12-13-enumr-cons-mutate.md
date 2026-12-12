# 窓の配列をブロックが書き換える `each_cons`（2026-12-13）

## 背景

docs/decisions/2026-12-13-enumr-slice-mutate.md で、`each_slice` の区切りの配列をブロックが書き換える形を証明した。`each_cons` は
「残したこと」にしていた。`enumr_each_cons_stopsETXM` は、利用者のブロックが書き換えてよい番地 `W` を呼び出しより前の番地に限っている
（前提 `hWt`）。`each_cons` は窓の値を何回にもわたって持ち越し、窓の中の値の配列（`[組の配列, memo]` など）は続く窓と同じものを
指すので、`each_slice` と同じように `hWt` を外すことはできない。書き換えてよい番地を回ごとに変える約束が要る。

## 決めたこと

意味論は変えていない。

- `each_cons` の本体は、窓がそろった回に、組み立てかけの配列の写しを新しく作って利用者のブロックに渡す。その写しは、その回の
  ヒープの最後の番地にある。前の回までに受けた値と組み立てかけの配列は、それより前の番地にある
- 回ごとの約束は、既存の `ChunkStopsETXSG` の `SR`（ブロックと全体が保つヒープの関係）で言う。`consSR L H H'` は「`L` 以上で、ヒープ `H`
  の最後の番地より前の番地は変わらない」。ブロックはその回の窓の配列と、そのあとに作った番地を書き換えてよい。窓の中の値の配列は
  この約束の外なので、書き換えられない（CRuby でも次の窓に届く）
- `enumr_each_cons_stopsETXSG`（新しい `EnumrConsMutateLemmas`）は、中の `%each_pack` が `ChunkStopsETXM` なら、`each_cons(n)` が
  `ChunkStopsETXSG`（`SR` は `consSR`、`W` は呼び出しより後ろの番地を含んでよい）を満たすことを言う。窓の関係は `heldConsLR`
  （`heldConsR` に「窓はそのときのヒープの最後の番地」を足したもの）。値の関係 `Rin` には、`hstab`（`M` より前の書き換えで崩れない）の
  かわりに `hloc`（ヒープの `M` 以上・長さ未満の番地だけで決まる）を求める。窓の配列は値より後ろにあり、そこへの書き換えは `hstab` では
  扱えないため。値を受けた回のヒープの長さ `L` を覚え、「先頭 `L` 個で `Rin`」を不変条件にした
- そのために `cons_blk_runEFHM`・`cons_blk_stepEQH` の前提 `hY` を強めた（ブロックの結果のヒープの関係を `HeapUpd Wu` から
  `HeapUpd (Wu ∨ ヒープの最後の番地以降)` に緩め、渡す窓がヒープの最後の番地にあることを前提に足した）。どちらも補題を強める変更で、
  呼んでいた補題は `.mono` で合わせただけ
- `hash_ewo_cons_chunkStopsETXSG`（`h.each_with_object(g).each_cons(n)`）を足した。受け側は既存の `ChunkStopsETXSG` 版
  （`enumr_pred_TXBSG`・`enumr_count_TXSG`・`enumr_find_index_TXBSG`・`enumr_find_TXBSG`）をそのまま使える（`SR h h` は `consSR_refl`）
- 仕様は tests/programs/hash_ewo_cons_mutate.rb（`Specs/HashEwoConsMutate`）。CRuby・Spinel・意味論で一致する

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `hash_ewo_cons_last_any_call` | `h.each_with_object([]).each_cons(k).any? { \|s\| break nil if s[0][0][1] < 0; s[0] = s.last; s[0][0][1] > t }` | `breakPredVal`（窓の最後の組の値が `t` より大きい窓、最初の組の値が負の窓が先なら nil） |
| `hash_ewo_cons_dup_count_call` | `h.each_with_object([]).each_cons(k).count { \|s\| s << s[0]; s.last[0][1] > t }` | 最初の組の値が `t` より大きい窓の数 |
| `hash_ewo_cons_second_index_call` | `h.each_with_object([]).each_cons(k).find_index { \|s\| break nil if s[0][0][1] > t; s[0] = s[1]; s[0][0][1] == u }` | `breakIdxVal`（2番目の組の値が `u` の窓） |
| `hash_ewo_cons_dup_find_call` | `h.each_with_object([]).each_cons(k).find { \|s\| break nil if s[0][0][1] < 0; s << s[0]; s[0][0][1] > t }` | nil か、末尾に先頭をもう1つ足したあとの窓（`HashConsDupAt`） |

## 残したこと

- 窓の中の値の配列をブロックが書き換える形（`s[0][0][1] = x`）。次の窓の値が変わるので、値の関係を回ごとに書き換えながら持ち越す
  約束が要る
- Hash の `each_with_index`、配列・Range の `each_with_index` に `each_cons` を重ねた形への当てはめ（`hloc` を示せば同じ補題が使える）
- 配列・Range の `each_with_index.each_slice(k)` で区切りを書き換える仕様（段階260 の補題で書ける）
