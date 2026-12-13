# 配列・Range の each_with_index の窓の書き換えを持ち越すブロックが、ブロックの外の配列も書き換える形（2026-12-14）

## 背景

docs/decisions/2026-12-14-hash-ewi-cons-carry-memo.md で、Hash の `each_with_index.each_cons(n)` のブロックが窓の組の書き換えを
持ち越しながら、ブロックの外のローカル変数の配列 `m` も書き換える形を書いた。残したことの1つ目が、配列・Range の
`each_with_index` の版つき（`ArrEwiConsCarryLemmas`）に同じように外の配列を重ねた形だった。

## 決めたこと

意味論も共通の補題も変えていない。仕様のファイルに `consSRV_set_low` を足しただけ。

- 配列・Range の版つきの約束は `consSRVF` ではなく `consSRV`（値の配列そのものを書き換えてよい形）なので、
  `consSRV_eq_F` で `consSRVF` に直して `EnumrConsCarryMemoLemmas.consSRVF_set_low` を使う（`consSRV_set_low`）。
  値の関係 `ewiCR` は番地 `M` 以上だけで決まる（`ewiCR_loc`）
- 仕様では、Hash の版と同じく、ブロックが書き換えてよい番地 `W` を「呼び出しより後ろか `m` の番地」にし、`m` の中身を
  不変条件 `J` に持たせる。窓の2番目の値の配列の番地 `p1` は呼び出しより後ろ（`heldEwiCR_one` の `L ≤ p1`）なので、
  `m` の番地と違うことは番地の大小だけで言える（Hash の版では中身を見て区別していた）
- 3つのうち1つを Range にして（`range_ewi_cons_carry_acc_index`）、`range_ewi_cons_chunkStopsETXSGV` にも外の配列を重ねた
- 仕様は tests/programs/ewi_cons_carry_memo.rb（`Specs/EwiConsCarryMemo`）。CRuby と意味論で一致する。
  固定した版の Spinel は `each_with_index` の Enumerator に `each_cons` を重ねた呼び出しを受けつけない（既存の tests/programs/ewi_cons_carry.rb と同じ）

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `arr_ewi_cons_carry_collect_call` | `m = []; c = xs.each_with_index.each_cons(k).count { \|s\| s[1][0] = s[0][0] + s[1][0]; m << s[1][0]; s[1][0] > t }; m << c; m` | 前からの和 `preSums vf S` のあとに数を足した配列 |
| `range_ewi_cons_carry_acc_index_call` | `m = [0]; (lo..up).each_with_index.each_cons(k).find_index { \|s\| …; m[0] = m[0] + s[1][0]; m[0] > t }` | 前からの和の和 `accSum vf (j + 1)` が `t` より大きい最初の窓（`breakIdxVal`） |
| `arr_ewi_cons_carry_any_collect_call` | `m = []; r = …any? { \|s\| …; m << s[1][0]; break nil if s[1][0] < 0; s[1][0] > t }; m << r; m` | 止まった窓までの前からの和（`visitLen`）のあとに `any?` の値（`breakPredVal`）を足した配列 |

`preSum`・`carryCv`・`heldEwiCR_one` は `Specs/EwiConsCarry` の、`preSums`・`accSum`・`visitLen` は `Specs/HashEwoConsCarryMemo` のものを
使い回した。3つとも `Specs/EwiConsCarry` と `Specs/HashEwiConsCarryMemo` の証明を合わせて写し、1回で通った。

## 残したこと

- `each_with_object` を2段重ねた形（`xs.each_with_index.each_with_object(m).each_cons(k)`）
