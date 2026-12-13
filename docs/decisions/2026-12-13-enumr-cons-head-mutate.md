# `each_cons` で窓の先頭の値の配列をブロックが書き換える（2026-12-13）

## 背景

docs/decisions/2026-12-13-enumr-cons-mutate.md と docs/decisions/2026-12-13-arr-ewi-mutate.md で、窓の配列をブロックが書き換えてよい
`each_cons` の約束（`enumr_each_cons_stopsETXSG`、回ごとの約束 `consSR`）を作った。窓の中の値の配列（`[値, 番号]` など）は
「次の窓と同じものなので書き換えない」として、`consSR` の外に置いていた。

けれども窓 `j` の先頭の値（`s[0]`、中の Enumerator が `j` 回目に渡した値）は、次の窓 `j + 1` 以降には入らない。そこを書き換えても、
あとの窓には届かない。2番目より後ろの値（`s[1]` など）は次の窓にも入るので、そちらの書き換えは値の関係を回ごとに書き換えながら
持ち越す約束が要る。

## 決めたこと

意味論は変えていない。

- `consSR L H H'` を弱めた。これまでは「`L` 以上でヒープ `H` の最後の番地より前は変わらない」だった。これからは、その番地のうち
  窓の先頭の値の配列（`consHead H p`: `H` の最後の番地の配列の先頭が番地 `p` の配列）は書き換えてよい。ブロックに求める約束が弱くなる
  ので、`enumr_each_cons_stopsETXSG` は強くなる。既存の仕様は `consSR_set`・`consSR_refl` をそのまま使えた
- `enumr_each_cons_stopsETXSG` に前提 `hpos`（値の関係 `Rin i M H v` で、値が番地 `p` の配列なら `M ≤ p < H` の長さ）を足した。
  不変条件には「残っている値 `t` の番地は、`t` より前の残っている値の番地より後ろ」を足し、窓の先頭の値の配列への書き込みが、
  あとの窓に残る値の関係を崩さないことを示した。残す値の範囲は、`i` 個受けたあと `i + 1 - n` 番目からにした（これまでは `i - n` 番目から。
  先頭の値は窓を抜けたら要らない）
- そのために `cons_blk_runEFHM`・`cons_blk_stepEQH`（`EnumrConsNextLemmas`・`EnumrConsFreshLemmas`）の前提 `hWt`・`hWu`（ブロックが書き換える
  番地 `Wu` は呼び出しより前）を、`hWur`（`Wu` の番地は受けたときのヒープの中で、窓がそろう前の回は組み立てかけの窓の配列でない）に
  弱めた。これまでの前提からは `consInv_wur` で出る。どちらも補題を強める変更
- 呼ぶ側の値の関係には `hpos` を足した: `ewiR_pos`（配列・Range の `each_with_index`）、`hashEwoR_pos`（Hash の `each_with_object`）、
  `hashEwiR_pos`（Hash の `each_with_index`）
- Hash の `each_with_index` に `each_cons` を重ねた形を `ChunkStopsETXSG` で言う `hash_ewi_cons_chunkStopsETXSG` を足した
  （新しい `HashEwiConsMutateLemmas`。`hashEwiR_loc` が `hloc`）
- 仕様は tests/programs/ewi_cons_head_mutate.rb（`Specs/EwiConsHeadMutate`）。CRuby と意味論で一致する。固定した版の Spinel は、
  `each_with_index` の Enumerator に `each_cons` を重ねた呼び出しを受けつけない（`spinel-refuses`）

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `arr_ewi_cons_head_any_call` | `xs.each_with_index.each_cons(k).any? { \|s\| break nil if s[0][0] < 0; s[0][0] = s.last[0]; s[0][0] > t }` | `breakPredVal`（最後の値が `t` より大きい窓、最初の値が負の窓が先なら nil） |
| `range_ewi_cons_head_count_call` | `(lo..up).each_with_index.each_cons(k).count { \|s\| s[0][0] = s.last[0]; s[0][0] > t }` | 最後の値が `t` より大きい窓の数 |
| `hash_ewi_cons_head_index_call` | `h.each_with_index.each_cons(k).find_index { \|s\| break nil if s[0][1] > t; s[0][0] = s.last[0]; s[0][0][1] == u }` | `breakIdxVal`（最後の組の値が `u` の窓、先頭の番号が `t` より大きい窓が先なら nil） |
| `hash_ewi_cons_head_count_call` | `h.each_with_index.each_cons(k).count { \|s\| s[0][0] = s.last[0]; s[0][0][1] > t }` | 最後の組の値が `t` より大きい窓の数 |

Hash の2つは、キーが整数であることを前提にした。窓の先頭の `[組の配列, 番号]` の配列と、窓の最後の組の配列が別の番地であることを、
中身の違い（片方は配列を指す値、片方は整数）から出すため。

## 残したこと

- 窓の2番目より後ろの値の配列を書き換える形（`s[1][0] = x`）。次の窓の値が変わるので、値の関係を回ごとに書き換えながら持ち越す約束が要る
- Hash の `each_with_object`・`each_with_index` で、窓の先頭の組の配列（`s[0][0]`）の中を書き換える形（`s[0][0][1] = x`）。
  `consHead` は窓の先頭の値の配列だけを許すので、組の配列まで広げるには、値が持つ番地の集まりを値の関係に持たせる必要がある
