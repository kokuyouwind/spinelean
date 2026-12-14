# 配列・Range の each_with_index.each_cons(k).with_index(o) に each_with_object(m) を重ね、窓の書き換えを持ち越す形（2026-12-14）

## 背景

docs/decisions/2026-12-14-ewi-cons-wi-carry.md の残したことが、`with_index(o)` と `each_with_object(m)` を両方 `each_cons` の上に
重ねた形だった（`xs.each_with_index.each_cons(k).with_index(o).each_with_object(m)`、ブロック引数 `|(s, j), w|`）。ブロックは窓 `s` の
2番目の値の `[x, i]` を書き換えて次の窓に持ち越しながら、`with_index` の番号 `j` を読み、memo `w` も書き換える。

`with_index` の Enumerator は窓ごとに組の配列 `[窓, o + 窓の位置]` を、その上の `each_with_object` の Enumerator はさらに組の配列
`[[窓, o + 窓の位置], m]` を、ヒープの末尾に足してからブロックに渡す。組の配列が2段になるので、`each_cons` の窓の回の約束 `consSRV`
（ヒープの最後の番地が窓の配列）は、最後の2つの番地を除いたヒープで言うことになる。

## 決めたこと

意味論は変えていない。共通の補題のファイル `ArrEwiConsWiEwoCarryLemmas` を足した。

- 新しい「2段」の補題は要らなかった。`ewo_enumr_chunkStopsETXSGL`（外の約束を最後の番地を除いたヒープで言う形）は、中の約束の
  ヒープの関係 `SR` を何でも受け取る。そこで `with_index(o)` の版 `arr_ewi_cons_wi_chunkStopsETXSGV`（`SR H H' = consSRV … H.dropLast H'`）
  をそのまま中に渡すと、外の約束は `consSRV … H.dropLast.dropLast H'` になる。`hs0`・`hs1` は `consSRV_of_le` で済む
- `arr_ewi_cons_wi_ewo_chunkStopsETXSGV`・`range_ewi_cons_wi_ewo_chunkStopsETXSGV` は、その重ね合わせ。渡す値の関係は
  `ewoLRF (wiLRF (heldConsLRV …) o) m`
- `consSRV_set_of_dropLast2` は、最後の2つの番地を除いたヒープで言った窓の書き換えの約束を、2つを残したヒープの書き換えに移す
- ブロックの分解の引数 `(s, j)` は、意味論では `%d0` で組 `[窓, o + j]` を受け取ってから多重代入 `s, j = %d0` をする形
  （`masgnM_vars_arr`）。`ewoLRF` を開いた値 `x0` が組の配列の番地、`wiLRF` を開くとその中身が `[窓, o + i]` と分かる
- 仕様は tests/programs/ewi_cons_wi_ewo_carry.rb（`Specs/EwiConsWiEwoCarry`）。CRuby と意味論で一致する
  （固定した版の Spinel は `each_with_index.each_cons` を受けつけない）

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `arr_ewi_cons_wi_ewo_carry_collect_call` | `…with_index(o).each_with_object(m).count { \|(s, j), w\| s[1][0] = s[0][0] + s[1][0]; w << s[1][0]; s[1][0] > j }` のあと `m << c` | memo は前からの和 `preSums vf S` のあとに、前からの和が番号 `o + j` より大きい窓の数（`cntPos`） |
| `range_ewi_cons_wi_ewo_carry_acc_index_call` | `(lo..up)…with_index(o).each_with_object([0]).find_index { \|(s, j), w\| …; w[0] = w[0] + s[1][0]; w[0] > t + j }` | 前からの和の和 `accSum vf (j + 1)` が `t + (o + j)` より大きい最初の窓（`breakIdxVal`） |
| `arr_ewi_cons_wi_ewo_carry_any_collect_call` | `…each_with_object(m).any? { \|(s, j), w\| …; w << s[1][0]; break nil if s[1][0] < 0; s[1][0] > t + j }` のあと `m << r` | memo は止まった窓までの前からの和（`visitLen`）のあとに `any?` の値（`breakPredVal`） |

3つとも `Specs/EwiConsEwoCarry` の証明を写し、`with_index` の Enumerator を1段足し（ヒープが1つ長くなる）、ブロックの引数の結び方を
`%d0` と多重代入に変え、`arrGet_of_dropLast` を2回かけた。窓の2番目と memo を書き換えたヒープの約束は `consSRV_carry_memo2` にまとめた。

## 残したこと

- 順を逆にした形（`each_cons(k).each_with_object(m).with_index(o)`、ブロック引数 `|(s, w), j|`）。補題は
  `wi_enumr_chunkStopsETXSGL` を `arr_ewi_cons_ewo_chunkStopsETXSGV` に重ねれば同じように出るはず
