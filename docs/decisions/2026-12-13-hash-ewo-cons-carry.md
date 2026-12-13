# Hash の `each_with_object` に `each_cons` を重ねて、値の組の配列の書き換えを次の窓に持ち越す（2026-12-13）

## 背景

docs/decisions/2026-12-13-hash-cons-pair-carry.md で、Hash の `each_with_index.each_cons(n)` のブロックが窓の2番目の値の組の配列
（`s[1][0]`）を書き換えて次の窓に持ち越す形を、値が持つ番地 `Fv` で言う `consSRVF`・`enumr_each_cons_stopsETXSGVF` で書いた。
`each_with_object(g)` の値は `[組の配列, memo]` で、memo は呼び出しより前に作った配列なので、値の配列の中の配列をどれも値が持つ番地とする
`pairArrs` は、`enumr_each_cons_stopsETXSGVF` の前提 `hfp`（値が持つ番地は呼び出しより後ろ）を満たさない（前回の記録の「残したこと」の1つ目）。

## 決めたこと

意味論は変えていない。共通の補題（`enumr_each_cons_stopsETXSGVF`）も変えていない。

- 値が持つ番地を、値の配列と、その先頭の要素の配列（組の配列）に絞った `headArrs` を足した。memo は2番目の要素なので入らない
- 新しい `HashEwoConsCarryLemmas` に、版つきの値 `hashEwoCR cv g len`（版 `j` の `i` 番目の値は `[組の配列, g]` で、組の配列の中身は `cv j i`）、
  `hash_ewo_cons_chunkStopsETXSGV`（`h.each_with_object(g).each_cons(n)` の Enumerator の `%each_pack` を `consSRVF headArrs` で）、
  `consSRVF_hashEwoCR_set1`（窓の2番目の値の組の配列だけを書き換えたときの `consSRVF`）を置いた。`each_with_index` 版と違い値に番号がないので、
  窓の番号 `j` は書き換える組の中身から決める（`hx` が `arrGet H r1 = some (cv j (j + 1))` を受け取る。仕様ではキーがどれも違うことから出す）
- 仕様は tests/programs/hash_ewo_cons_carry.rb（`Specs/HashEwoConsCarry`）。ブロックは前回と同じく `s[1][0][1] = s[0][0][1] + s[1][0][1]` で
  前からの和を書き込む。`count` は memo `[t]` の先頭を `s[0][1][0]` で読んで比べる（ブロックは memo を書き換えないので、いつも `t`）。
  CRuby・Spinel・意味論で一致する

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `hash_ewo_cons_carry_count_call` | `h.each_with_object([t]).each_cons(k).count { \|s\| s[1][0][1] = s[0][0][1] + s[1][0][1]; s[1][0][1] > s[0][1][0] }` | 前からの和 `preSum vf (j + 1)` が `t` より大きい窓の数 |
| `hash_ewo_cons_carry_index_call` | `h.each_with_object([]).each_cons(k).find_index { \|s\| …; s[1][0][1] > t }` | そういう最初の窓の位置（`breakIdxVal`） |
| `hash_ewo_cons_carry_any_call` | `any? { \|s\| …; break nil if s[1][0][1] < 0; s[1][0][1] > t }` | `breakPredVal`（前からの和が負の窓が先なら nil） |

`count` の仕様は kernel の検査が既定の上限（200000）を越えたので、`set_option maxHeartbeats 800000 in` をつけた。

## 見送ったこと

- `each_with_index` 版の `pairArrs` を `headArrs` に揃えること。`each_with_index` の値の2番目は整数なので、`headArrs` でも同じ補題が書ける。
  ただし前回の補題の主張が変わるだけで、書ける Ruby は増えないので、今回は触れていない
- 配列・Range の `each_with_index` の版つき（`ArrEwiConsCarryLemmas`）を `consSRVF` に寄せること（前回の記録の「残したこと」の2つ目）。
  `consSRV = consSRVF (値の配列そのもの)`（`consSRV_eq_F`）なので主張の書き換えになるだけで、書ける Ruby は増えない

## 残したこと

- ブロックが memo を書き換えながら、窓の組の書き換えを持ち越す形（memo の番地をブロックの `W` に入れ、`J` で memo の中身を持つ）
