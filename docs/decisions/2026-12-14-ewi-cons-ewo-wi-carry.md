# 配列・Range の each_with_index.each_cons(k).each_with_object(m) に with_index(o) を重ね、窓の書き換えを持ち越す形（2026-12-14）

## 背景

docs/decisions/2026-12-14-ewi-cons-wi-ewo-carry.md の残したことが、`with_index(o)` と `each_with_object(m)` を重ねる順を逆にした形だった
（`xs.each_with_index.each_cons(k).each_with_object(m).with_index(o)`、ブロック引数 `|(s, w), j|`）。ブロックは窓 `s` の2番目の値の
`[x, i]` を書き換えて次の窓に持ち越しながら、memo `w` を書き換え、`with_index` の番号 `j` を読む。

`each_with_object` の Enumerator は窓ごとに組の配列 `[窓, m]` を、その上の `with_index` の Enumerator はさらに組の配列
`[[窓, m], o + 窓の位置]` を、ヒープの末尾に足してからブロックに渡す。組の配列が2段になるのは前の形と同じで、`each_cons` の窓の回の
約束 `consSRV` は、最後の2つの番地を除いたヒープで言う。

## 決めたこと

意味論は変えていない。共通の補題のファイル `ArrEwiConsEwoWiCarryLemmas` を足した。

- `wi_enumr_chunkStopsETXSGL`（`with_index(o)` の外の約束を最後の番地を除いたヒープで言う形）は、中の約束のヒープの関係 `SR` を
  何でも受け取る。そこで `each_with_object(m)` の版 `arr_ewi_cons_ewo_chunkStopsETXSGV`（`SR H H' = consSRV … H.dropLast H'`）を
  そのまま中に渡すと、外の約束は `consSRV … H.dropLast.dropLast H'` になる。前の形と同じく新しい「2段」の補題は要らなかった
- `arr_ewi_cons_ewo_wi_chunkStopsETXSGV`・`range_ewi_cons_ewo_wi_chunkStopsETXSGV` は、その重ね合わせ。渡す値の関係は
  `wiLRF (ewoLRF (heldConsLRV …) m) o`
- ブロックの分解の引数 `(s, w)` は、意味論では `%d0` で組 `[窓, m]` を受け取ってから多重代入 `s, w = %d0` をする形
  （`masgnM_vars_arr`）。番号 `j` はブロックの2番目の引数にそのまま入る
- 仕様は tests/programs/ewi_cons_ewo_wi_carry.rb（`Specs/EwiConsEwoWiCarry`）。CRuby と意味論で一致し、出力は前の形
  （ewi_cons_wi_ewo_carry.rb）と同じ（固定した版の Spinel は `each_with_index.each_cons` を受けつけない）

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `arr_ewi_cons_ewo_wi_carry_collect_call` | `…each_with_object(m).with_index(o).count { \|(s, w), j\| s[1][0] = s[0][0] + s[1][0]; w << s[1][0]; s[1][0] > j }` のあと `m << c` | memo は前からの和 `preSums vf S` のあとに、前からの和が番号 `o + j` より大きい窓の数（`cntPos`） |
| `range_ewi_cons_ewo_wi_carry_acc_index_call` | `(lo..up)…each_with_object([0]).with_index(o).find_index { \|(s, w), j\| …; w[0] = w[0] + s[1][0]; w[0] > t + j }` | 前からの和の和 `accSum vf (j + 1)` が `t + (o + j)` より大きい最初の窓（`breakIdxVal`） |
| `arr_ewi_cons_ewo_wi_carry_any_collect_call` | `…with_index(o).any? { \|(s, w), j\| …; w << s[1][0]; break nil if s[1][0] < 0; s[1][0] > t + j }` のあと `m << r` | memo は止まった窓までの前からの和（`visitLen`）のあとに `any?` の値（`breakPredVal`） |

3つとも `Specs/EwiConsWiEwoCarry` の証明を写し、Enumerator を作る順と、ブロックの引数の結び方（`%d0` と `j`、多重代入は `s, w`）を
入れ替えた。窓の2番目と memo を書き換えたヒープの約束は `Specs.EwiConsWiEwoCarry.consSRV_carry_memo2` をそのまま使う。
Range の版は memo `[0]` を `each_cons` の Enumerator のあと、`each_with_object` の前に作る。

## 残したこと

- 3段以上の重ね（`with_index` を2回など）は、同じ考えで `dropLast` を重ねれば出るはず
