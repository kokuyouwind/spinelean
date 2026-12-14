# 配列・Range の each_with_index.each_cons(k) に each_with_object(memo) を重ね、窓の書き換えを持ち越す形（2026-12-14）

## 背景

docs/decisions/2026-12-14-ewi-ewo-cons-carry-memo.md の残したことが、`each_with_object` を `each_cons` の上に重ねた形
（`xs.each_with_index.each_cons(k).each_with_object(m)`、ブロック引数 `|s, w|`）だった。ブロックは窓 `s` の2番目の値の `[x, i]` を
書き換えて次の窓に持ち越しながら、memo `w` も書き換える。

`each_with_object` の Enumerator は、窓ごとに組の配列 `[窓, memo]` をヒープの末尾に足してからブロックに渡す。`each_cons` の
窓の回の約束 `consSRV` は「ヒープの最後の番地が窓の配列」で言うので、組を足したヒープの上では言えない。既存の
`ewo_enumr_chunkStopsETXSG` は、ヒープの関係 `SR` が末尾への追加（`SR H (H ++ [o])`）と推移律で閉じることを求めるが、`consSRV` は
窓ごとに版を1つ進めるので、どちらも成り立たない。

## 決めたこと

意味論は変えていない。共通の補題のファイル `ArrEwiConsEwoCarryLemmas` を足した。

- 外の約束を「ヒープの最後の番地（組の配列）を除いたヒープ」で言う。`ewo_enumr_chunkStopsETXSGL` は、中の Enumerator の約束
  （ヒープの関係 `SR`）から、`each_with_object(g)` の Enumerator の約束（ヒープの関係 `fun H H' => SR H.dropLast H'`）を出す。
  渡す値の関係 `ewoLRF R0 g` は「ヒープの最後の番地の組の配列 `[x, g]` で、`x` は最後の番地を除いたヒープで `R0`」。
  証明は `ewo_enumr_chunkStopsETXSG` の写しで、`SR` の追加と推移律の代わりに `List.dropLast_concat` を使う
- 外の `SR` を `SR` 自身で言わずに `dropLast` で包んだのは、利用者のブロックが見るヒープ（組を足したもの）から、窓が最後の番地に
  あるヒープを機械的に取り出せるから。版つきの値の関係 `heldConsLRV (ewiCR cv len)`・`consSRV_ewiCR_set1` をそのまま使える
- `arr_ewi_cons_ewo_chunkStopsETXSGV`・`range_ewi_cons_ewo_chunkStopsETXSGV` は、`arr_ewi_cons_chunkStopsETXSGV`・
  `range_ewi_cons_chunkStopsETXSGV` に `ewo_enumr_chunkStopsETXSGL` を重ねたもの
- 仕様の証明で組を除いたヒープの事実を元のヒープに移す補題 `ewoLRF_get`・`arrGet_of_dropLast`・`consSRV_append_right`・
  `consSRV_set_of_dropLast` を足した
- 仕様は tests/programs/ewi_cons_ewo_carry.rb（`Specs/EwiConsEwoCarry`）。CRuby と意味論で一致する
  （固定した版の Spinel は `each_with_index.each_cons` を受けつけない）

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `arr_ewi_cons_ewo_carry_collect_call` | `m = []; c = xs.each_with_index.each_cons(k).each_with_object(m).count { \|s, w\| s[1][0] = s[0][0] + s[1][0]; w << s[1][0]; s[1][0] > t }; m << c; m` | 前からの和 `preSums vf S` のあとに数を足した配列 |
| `range_ewi_cons_ewo_carry_acc_index_call` | `(lo..up).each_with_index.each_cons(k).each_with_object([0]).find_index { \|s, w\| …; w[0] = w[0] + s[1][0]; w[0] > t }` | 前からの和の和 `accSum vf (j + 1)` が `t` より大きい最初の窓（`breakIdxVal`） |
| `arr_ewi_cons_ewo_carry_any_collect_call` | `m = []; r = …any? { \|s, w\| …; w << s[1][0]; break nil if s[1][0] < 0; s[1][0] > t }; m << r; m` | 止まった窓までの前からの和（`visitLen`）のあとに `any?` の値（`breakPredVal`）を足した配列 |

3つとも `Specs/EwiConsCarryMemo` の証明を写した（`each_with_object` の Enumerator を1段足し、ブロック引数を `|s, w|` に、
窓の事実は `ewoLRF_get` と `arrGet_of_dropLast` で組を除いたヒープから移す）。窓の2番目と memo を書き換えたヒープの約束は
`consSRV_carry_memo` にまとめた。

## 残したこと

- `with_index(o)` と `each_with_object(m)` を両方重ねた形
- `each_cons` の上に `with_index(o)` を重ねた形（`xs.each_with_index.each_cons(k).with_index(o)`。`with_index` も値ごとに組の配列を足すので、
  同じ `dropLast` の考えで言えるはず）
