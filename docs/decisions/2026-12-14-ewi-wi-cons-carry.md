# 配列・Range の each_with_index に with_index と each_cons を重ね、窓の書き換えを持ち越す形（2026-12-14）

## 背景

docs/decisions/2026-12-14-ewi-ewo-cons-carry-memo.md の残したことのうち、`with_index(off)` を2段目に重ねた形
（`xs.each_with_index.with_index(o).each_cons(k)`）を扱う。値は `[[x, i], o + i]` で、ブロックは窓の2番目の値の `[x, i]` を
書き換えて次の窓に持ち越しながら、`with_index` の番号を読む。

もう1つの候補だった `xs.each_with_index.each_cons(k).each_with_object(m)` は、`each_with_object` が窓の配列ごとに組を作り、
ブロックの引数が `|s, m|` になるので、今の `each_cons` の持ち越しの補題（窓を回している Enumerator の `%each_pack`）の上にもう1段の
`each_with_object` の受け渡しを足す必要がある。値の形が段階270と同じで補題をほぼそのまま使える `with_index(o)` の形を先にした。

## 決めたこと

意味論は変えていない。共通の補題のファイル `ArrEwiWiConsCarryLemmas` を足した。

- 値の形 `[[x, i], o + i]` は段階270の `[[x, i], g]` と同じ形だが、2番目が番号で変わるので、版つきの値の関係 `hashEwoCR` を
  2番目を `gf i` にした `pairGCR` に広げて写した（`hashEwoCR cv g` は `pairGCR cv (fun _ => g)` と同じ中身。既存の定義と証明は変えていない）
- Enumerator に重ねた `with_index(off)` の `%each_pack` を、値の番地をその回の始まりのヒープの長さで言う形（`ChunkStopsETXM`）で言う
  `wi_enumr_chunkStopsETXM` を足した。`ewo_enumr_chunkStopsETXM` の証明に、`wi_chunkStopsETXSG` の番号 `%i` を足していく部分を入れた
- `arr_ewi_wi_cons_chunkStopsETXSGV`・`range_ewi_wi_cons_chunkStopsETXSGV` は、`arr_ewi_pack_stopsETXM`・`range_ewi_pack_stopsETXM` に
  `wi_enumr_chunkStopsETXM` と `enumr_each_cons_stopsETXSGVF` を重ねたもの。前提に `o + j`（`j` は値の数まで）がモードに収まることが加わる
- 仕様は tests/programs/ewi_wi_cons_carry.rb（`Specs/EwiWiConsCarry`）。CRuby と意味論で一致する。固定した版の Spinel は
  `each_with_index.with_index(o).each_cons` を受けつけない（`each_with_index.each_cons` と同じ。間に `each_with_object` を挟んだ段階270の形は受けつける）

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `arr_ewi_wi_cons_carry_count_call` | `xs.each_with_index.with_index(o).each_cons(k).count { \|s\| s[1][0][0] = s[0][0][0] + s[1][0][0]; s[1][0][0] > s[1][1] }` | 前からの和 `preSum vf (j + 1)` が番号 `o + (j + 1)` より大きい窓の数（`cntPos`） |
| `range_ewi_wi_cons_carry_index_call` | `(lo..up).each_with_index.with_index(o).each_cons(k).find_index { \|s\| …; s[1][0][0] - s[1][1] > t }` | 前からの和から番号を引いた値が `t` より大きい最初の窓（`breakIdxVal`） |
| `arr_ewi_wi_cons_carry_any_call` | `xs.each_with_index.with_index(o).each_cons(k).any? { \|s\| …; break nil if s[1][0][0] < 0; s[1][0][0] > t + s[0][1] }` | 負の窓が先なら nil、`t + (o + j)` より大きい窓が先なら true、なければ false（`breakPredVal`） |

3つとも `Specs/EwiEwoConsCarryMemo` の証明から memo の部分を除き、`s[1][1]`・`s[0][1]` の読み出し（`arrIndex_pair_one`）を足して写した。

## 残したこと

- `each_with_object` を `each_cons` の上に重ねた形（`xs.each_with_index.each_cons(k).each_with_object(m)`）で窓を持ち越す形
- `with_index(o)` と `each_with_object(m)` を両方重ねた形（`xs.each_with_index.with_index(o).each_with_object(m).each_cons(k)`）
