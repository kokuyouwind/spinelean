# 配列・Range の each_with_index.each_cons(k) に with_index(o) を重ね、窓の書き換えを持ち越す形（2026-12-14）

## 背景

docs/decisions/2026-12-14-ewi-cons-ewo-carry.md の残したことの1つが、`with_index(o)` を `each_cons` の上に重ねた形
（`xs.each_with_index.each_cons(k).with_index(o)`、ブロック引数 `|s, j|`）だった。ブロックは窓 `s` の2番目の値の `[x, i]` を
書き換えて次の窓に持ち越しながら、`with_index` の番号 `j`（窓の位置に `o` を足したもの）を読む。

`with_index` の Enumerator も `each_with_object` と同じく、窓ごとに組の配列 `[窓, o + 窓の位置]` をヒープの末尾に足してから
ブロックに渡す。そのため `each_cons` の窓の回の約束 `consSRV`（ヒープの最後の番地が窓の配列）は、組を足したヒープでは言えない。
既存の `wi_chunkStopsETXSG` は、`each_with_object` の `ewo_enumr_chunkStopsETXSG` と同じく、ヒープの関係 `SR` が末尾への追加と
推移律で閉じることを求めるので使えない。

## 決めたこと

意味論は変えていない。共通の補題のファイル `ArrEwiConsWiCarryLemmas` を足した。

- `each_with_object` の版で入れた「外の約束を、ヒープの最後の番地（組の配列）を除いたヒープで言う」形をそのまま使う。
  `wi_enumr_chunkStopsETXSGL` は、中の Enumerator の約束（ヒープの関係 `SR`）から、`with_index(o)` の Enumerator の約束
  （ヒープの関係 `fun H H' => SR H.dropLast H'`）を出す。証明は `ewo_enumr_chunkStopsETXSGL` の写しに、`wi_chunkStopsETXSG` の
  番号の足し算（`%i` を1つ進める）を入れたもの。前提に、番号 `o + n` までがモードに収まること（`hfit`）が加わる
- 渡す値の関係 `wiLRF R0 o` は、`i` 番目について `ewoLRF R0 (.int (o + i))` と定義した。組の2番目が番号で変わるだけなので、
  `ewoLRF_get`・`arrGet_of_dropLast` など `each_with_object` の版の補題をそのまま使える
- `arr_ewi_cons_wi_chunkStopsETXSGV`・`range_ewi_cons_wi_chunkStopsETXSGV` は、`arr_ewi_cons_chunkStopsETXSGV`・
  `range_ewi_cons_chunkStopsETXSGV` に `wi_enumr_chunkStopsETXSGL` を重ねたもの
- 仕様は tests/programs/ewi_cons_wi_carry.rb（`Specs/EwiConsWiCarry`）。CRuby と意味論で一致する
  （固定した版の Spinel は `each_with_index.each_cons` を受けつけない）

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `arr_ewi_cons_wi_carry_count_call` | `xs.each_with_index.each_cons(k).with_index(o).count { \|s, j\| s[1][0] = s[0][0] + s[1][0]; s[1][0] > j }` | 前からの和 `preSum vf (j + 1)` が番号 `o + j` より大きい窓の数（`cntPos`） |
| `range_ewi_cons_wi_carry_index_call` | `(lo..up).each_with_index.each_cons(k).with_index(o).find_index { \|s, j\| …; s[1][0] - j > t }` | 前からの和から番号を引いた値が `t` より大きい最初の窓（`breakIdxVal`） |
| `arr_ewi_cons_wi_carry_any_call` | `xs.each_with_index.each_cons(k).with_index(o).any? { \|s, j\| …; break nil if s[1][0] < 0; s[1][0] > t + j }` | 負の窓が先なら nil、`t + (o + j)` より大きい窓が先なら true、どちらもなければ false（`breakPredVal`） |

3つとも `Specs/EwiConsEwoCarry` の証明から memo を除き、ブロック引数を `|s, j|` にして写した。窓の2番目を書き換えたヒープの約束は
`consSRV_carry` にまとめた（`consSRV_set_of_dropLast` と `consSRV_ewiCR_set1` の合成）。

## 残したこと

- `with_index(o)` と `each_with_object(m)` を両方重ねた形（`each_cons(k).with_index(o).each_with_object(m)` など。組の配列が2段になるので、
  外の約束を最後の2つの番地を除いたヒープで言うことになる）
