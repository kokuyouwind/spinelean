# 配列・Range の each_with_index に each_with_object と each_cons を重ね、窓の書き換えを持ち越しつつ memo に書く形（2026-12-14）

## 背景

docs/decisions/2026-12-14-ewi-cons-carry-memo.md の残したことが、`each_with_object` を2段目に重ねた形
（`xs.each_with_index.each_with_object(m).each_cons(k)`）だった。値は `[[x, i], m]` で、ブロックは窓の2番目の値の
`[x, i]` を書き換えて次の窓に持ち越しながら、memo `m` も書き換える。

## 決めたこと

意味論は変えていない。共通の補題のファイル `ArrEwiEwoConsCarryLemmas` を足した。

- 値の形 `[[x, i], g]` は Hash の `each_with_object(g)` の値 `[[キー, 値], g]` と同じなので、版つきの値の関係は
  `hashEwoCR`（組の中身を `[x, i]` にする）、ブロックが書き換えてよい番地は `headArrs` をそのまま使う。
  窓の2番目を書き換えたときの `consSRVF_hashEwoCR_set1`、窓の値を読む `heldHashEwoCR_at`、memo の書き換えの `consSRVF_set_low` も同じ
- 新しく要ったのは、Enumerator に重ねた `each_with_object(g)` の `%each_pack` を、値の番地をその回の始まりのヒープの長さで言う形
  （`ChunkStopsETXM`）で言う `ewo_enumr_chunkStopsETXM` だけ。`enumr_each_cons_stopsETXSGVF` が中の Enumerator にこの形を求める。
  既存の `ewo_enumr_chunkStopsETXSG` の証明を写した（値の関係 `ewoRFM`、組の配列はその回に作るので番地は `M` 以上）
- `arr_ewi_ewo_cons_chunkStopsETXSGV`・`range_ewi_ewo_cons_chunkStopsETXSGV` は、`arr_ewi_pack_stopsETXM`・`range_ewi_pack_stopsETXM` に
  `ewo_enumr_chunkStopsETXM` と `enumr_each_cons_stopsETXSGVF` を重ねたもの
- 仕様では、2番目の値の `[x, i]` が窓のほかの値が持つ配列と違うことを番号で言える（`heldEwiPairCv_one`）ので、Hash の版の
  キーがどれも違うという前提は要らない
- 仕様は tests/programs/ewi_ewo_cons_carry_memo.rb（`Specs/EwiEwoConsCarryMemo`）。CRuby・Spinel・意味論で一致する
  （固定した版の Spinel は `each_with_index.each_cons` は受けつけないが、間に `each_with_object` を挟んだこの形は受けつける）

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `arr_ewi_ewo_cons_carry_collect_call` | `m = []; c = xs.each_with_index.each_with_object(m).each_cons(k).count { \|s\| s[1][0][0] = s[0][0][0] + s[1][0][0]; s[0][1] << s[1][0][0]; s[1][0][0] > t }; m << c; m` | 前からの和 `preSums vf S` のあとに数を足した配列 |
| `range_ewi_ewo_cons_carry_acc_index_call` | `(lo..up).each_with_index.each_with_object([0]).each_cons(k).find_index { \|s\| …; s[0][1][0] = s[0][1][0] + s[1][0][0]; s[0][1][0] > t }` | 前からの和の和 `accSum vf (j + 1)` が `t` より大きい最初の窓（`breakIdxVal`） |
| `arr_ewi_ewo_cons_carry_any_collect_call` | `m = []; r = …any? { \|s\| …; s[0][1] << s[1][0][0]; break nil if s[1][0][0] < 0; s[1][0][0] > t }; m << r; m` | 止まった窓までの前からの和（`visitLen`）のあとに `any?` の値（`breakPredVal`）を足した配列 |

3つとも `Specs/HashEwoConsCarryMemo` の証明を写した（読む添字を `[1]` から `[0]` に、組の版を `ewiPairCv` に、Enumerator を1段足す）。

## 残したこと

- `each_with_object` を `each_cons` の上に重ねた形（`xs.each_with_index.each_cons(k).each_with_object(m)`）で窓を持ち越す形
- `with_index(off)` を2段目に重ねた形（`xs.each_with_index.with_index(o).each_cons(k)`）
