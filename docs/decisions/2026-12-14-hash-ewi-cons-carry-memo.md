# each_with_index の窓の組の書き換えを持ち越すブロックが、ブロックの外の配列も書き換える形（2026-12-14）

## 背景

docs/decisions/2026-12-13-hash-ewo-cons-carry-memo.md で、Hash の `each_with_object(m).each_cons(n)` のブロックが窓の組の書き換えを
持ち越しながら memo も書き換える形を書いた。残したことは「`each_with_index` の版つき（`HashEwiConsCarryLemmas`）に memo を重ねた形」。
`each_with_index` には memo がないので、`each_with_object` を2段重ねるか、ブロックの外のローカル変数の配列を memo の代わりにするかになる。

## 決めたこと

意味論も共通の補題も変えていない。ブロックの外のローカル変数 `m`（呼び出しより前に作った配列）をブロックが書き換える形にした。
ふつうの Ruby で `each_with_index` に集計を重ねるときの書き方で、2段重ねより読みやすい。

- `m` はブロックの環境から引く（`Ex.lookup "m"`）。番地は呼び出しのときのヒープの長さ `L` より前なので、前の決定の
  `EnumrConsCarryMemoLemmas.consSRVF_set_low` がそのまま使える（`hashEwiCR` の値の関係は `hashEwiCR_loc` で番地 `M` 以上だけで決まる）
- 仕様では、ブロックが書き換えてよい番地 `W` を「呼び出しより後ろか `m` の番地」にし、`m` の中身を不変条件 `J` に持たせる。
  `hash_ewi_cons_chunkStopsETXSGV` の前提（`¬ W a` など）は、Enumerator・Hash の番地が `m` と違うので満たせる
- 仕様は tests/programs/hash_ewi_cons_carry_memo.rb（`Specs/HashEwiConsCarryMemo`）。CRuby と意味論で一致する。
  固定した版の Spinel は `each_with_index` の Enumerator に `each_cons` を重ねた呼び出しを受けつけない（既存の tests/programs/hash_ewi_cons_carry.rb と同じ）

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `hash_ewi_cons_carry_collect_call` | `m = []; c = h.each_with_index.each_cons(k).count { \|s\| s[1][0][1] = s[0][0][1] + s[1][0][1]; m << s[1][0][1]; s[1][0][1] > t }; m << c; m` | 前からの和 `preSums vf S` のあとに数を足した配列 |
| `hash_ewi_cons_carry_acc_index_call` | `m = [0]; h.each_with_index.each_cons(k).find_index { \|s\| …; m[0] = m[0] + s[1][0][1]; m[0] > t }` | 前からの和の和 `accSum vf (j + 1)` が `t` より大きい最初の窓（`breakIdxVal`） |
| `hash_ewi_cons_carry_any_collect_call` | `m = []; r = …any? { \|s\| …; m << s[1][0][1]; break nil if s[1][0][1] < 0; s[1][0][1] > t }; m << r; m` | 止まった窓までの前からの和（`visitLen`）のあとに `any?` の値（`breakPredVal`）を足した配列 |

`preSums`・`accSum`・`visitLen` は `Specs/HashEwoConsCarryMemo` のものを使い回した。3つとも前の決定の証明を写して1回で通った。

## 残したこと

- 配列・Range の `each_with_index` の版つき（`ArrEwiConsCarryLemmas`）にブロックの外の配列を重ねた形
- `each_with_object` を2段重ねた形（`h.each_with_index.each_with_object(m).each_cons(k)`）
