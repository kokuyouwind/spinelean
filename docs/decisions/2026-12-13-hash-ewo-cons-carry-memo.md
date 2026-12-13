# 窓の組の書き換えを持ち越すブロックが memo も書き換える形（2026-12-13）

## 背景

docs/decisions/2026-12-13-hash-ewo-cons-carry.md で、Hash の `each_with_object(g).each_cons(n)` のブロックが窓の2番目の値の組の配列を
書き換えて次の窓に持ち越す形を書いた。そのブロックは memo を読むだけだった。残したことは「ブロックが memo を書き換えながら、
窓の組の書き換えを持ち越す形（memo の番地をブロックの `W` に入れ、`J` で memo の中身を持つ）」。

## 決めたこと

意味論は変えていない。共通の補題（`enumr_each_cons_stopsETXSGVF`・`hash_ewo_cons_chunkStopsETXSGV`）も変えていない。

- 窓の回の約束 `consSRVF` の前半は番地 `L`（呼び出しのときのヒープの長さ）以上しか縛らない。後半の値の関係 `hashEwoCR` は番地 `M`（`L` 以上）
  より後ろの中身だけで決まる。memo は呼び出しより前に作った配列なので、ブロックが memo を書き換えても `consSRVF` は崩れない。
  これを新しい `EnumrConsCarryMemoLemmas.consSRVF_set_low`（`L` より前の番地の書き換えは `consSRVF` を崩さない）にした
- 仕様では、ブロックが書き換えてよい番地 `W` を「呼び出しより後ろか memo の番地」にし、memo の中身を不変条件 `J` に持たせる。
  memo の番地は Enumerator の番地・Hash の番地と違うので、`hash_ewo_cons_chunkStopsETXSGV` の前提（`¬ W a` など）はそのまま満たせる
- 仕様は tests/programs/hash_ewo_cons_carry_memo.rb（`Specs/HashEwoConsCarryMemo`）。CRuby・Spinel・意味論で一致する

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `hash_ewo_cons_carry_collect_call` | `m = []; c = h.each_with_object(m).each_cons(k).count { \|s\| s[1][0][1] = s[0][0][1] + s[1][0][1]; s[0][1] << s[1][0][1]; s[1][0][1] > t }; m << c; m` | 前からの和 `preSums vf S` のあとに数を足した配列 |
| `hash_ewo_cons_carry_acc_index_call` | `h.each_with_object([0]).each_cons(k).find_index { \|s\| …; s[0][1][0] = s[0][1][0] + s[1][0][1]; s[0][1][0] > t }` | 前からの和の和 `accSum vf (j + 1)` が `t` より大きい最初の窓（`breakIdxVal`）。ブロックは前の回に memo に書いた値を読む |
| `hash_ewo_cons_carry_any_collect_call` | `m = []; r = …any? { \|s\| …; s[0][1] << s[1][0][1]; break nil if s[1][0][1] < 0; s[1][0][1] > t }; m << r; m` | 止まった窓までの前からの和（`visitLen`）のあとに `any?` の値（`breakPredVal`）を足した配列 |

3つとも kernel の検査が既定の上限を越えたので、`set_option maxHeartbeats` で上限を上げた。

## 残したこと

- 配列・Range の `each_with_index` の版つき（`ArrEwiConsCarryLemmas`・`HashEwiConsCarryLemmas`）に memo を重ねた形は、
  `each_with_object` を2段重ねる必要があり、今回は扱っていない
