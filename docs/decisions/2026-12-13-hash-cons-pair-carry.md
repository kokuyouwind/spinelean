# `each_cons` で Hash の値の組の配列をブロックが書き換えて次の窓に持ち越す（2026-12-13）

## 背景

docs/decisions/2026-12-13-enumr-cons-carry.md で、窓の2番目より後ろの値の配列をブロックが書き換えて次の窓に持ち越す `each_cons` の約束
（`consSRV`・`enumr_each_cons_stopsETXSGV`）を作った。`consSRV` の前半は、ブロックが書き換えてよい番地を「窓の中の値の配列」（`consWin`）に
限っていた。Hash の `each_with_index` の値は `[組の配列, 番号]` で、組の値を書き換える `s[1][0][1] = x` は値の配列の中の組の配列に書くので、
この約束では書けなかった（前回の記録の「残したこと」の1つ目）。

## 決めたこと

意味論は変えていない。

- 書き換えてよい番地を、値が持つ番地 `Fv : Heap → Value → Nat → Prop` で言う `consWinF Fv`・`consSRVF Fv Rv` を足した。後半（版を進める約束）は
  `consSRV` と同じ。`consSRV Rv = consSRVF (fun _ v p => v = .ref "Array" p) Rv`（`consSRV_eq_F`）
- `enumr_each_cons_stopsETXSGV` の証明を `enumr_each_cons_stopsETXSGVF` に一般化した。足した前提は `hfp`（値の関係がヒープの先頭 `L` 個で
  成り立てば、値が持つ番地は `M` 以上 `L` 未満）だけ。ブロックが書いてよい番地の集まり（証明の中の `Xb`）を、窓の値の番地そのものでなく
  「呼び出しより後ろで、この回の前のヒープの長さ未満の番地」にしたので、`Fv` によらず同じ証明が通る。これまでの `enumr_each_cons_stopsETXSGV`
  は `Fv := v = .ref "Array" p` の系として残した（主張は変えていない）
- Hash の `each_with_index` に当てはめた（新しい `HashEwiConsCarryLemmas`）。値が持つ番地は `pairArrs`（値の配列と、その中の配列）。
  版つきの値 `hashEwiCR cv len`（版 `j` の `i` 番目の値は `[組の配列, i]` で、組の配列の中身は `cv j i`）。`consSRVF_hashEwiCR_set1` は、
  ブロックが窓の2番目の値の組の配列だけを書き換えたときの `consSRVF`
- 仕様は tests/programs/hash_ewi_cons_carry.rb（`Specs/HashEwiConsCarry`）。ブロックが `s[1][0][1] = s[0][0][1] + s[1][0][1]` で、組の値に
  前からの和を書き込んでいく。組の配列は回すたびに Hash から作った配列なので、Hash は元のまま。CRuby と意味論で一致する。固定した版の Spinel は
  Hash の `each_with_index` の Enumerator に `each_cons` を重ねた呼び出しを受けつけない（`spinel-refuses`）

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `hash_ewi_cons_carry_count_call` | `h.each_with_index.each_cons(k).count { \|s\| s[1][0][1] = s[0][0][1] + s[1][0][1]; s[1][0][1] > t }` | 前からの和 `preSum vf (j + 1)` が `t` より大きい窓の数 |
| `hash_ewi_cons_carry_index_call` | 同じブロックの `find_index` | そういう最初の窓の位置（`breakIdxVal`） |
| `hash_ewi_cons_carry_any_call` | `any? { \|s\| s[1][0][1] = …; break nil if s[1][0][1] < 0; s[1][0][1] > t }` | `breakPredVal`（前からの和が負の窓が先なら nil） |

組の配列どうしが別の番地であることは、値の関係からは言えない（組の配列の中身はどれも `[整数, 整数]`）。仕様では、キーがどれも違うこと（`hkd`。
Hash のキーは違うので、整数のキーなら成り立つ）から出した。`any?` の `break` は書き込んだあとに置いた。`break` の回も版が進むので、
`B := True` で Hash が元のままであることを結論に持てる（配列版の `arr_ewi_cons_carry_any_call` は書き込む前に `break` するので `B := False`
にして、配列が元のままであることを `T`・`Q` に持たせていた。Hash は回しているあいだ `each` の数が変わるので、その形はとれない）。

## 残したこと

- Hash の `each_with_object` の Enumerator に `each_cons` を重ねた形。値 `[組の配列, memo]` の memo は呼び出しより前の番地なので、
  `pairArrs` は `hfp` を満たさない。値が持つ番地を「最初の要素の配列」に絞った `Fv` を作れば同じ補題で書ける
- 配列・Range の `each_with_index` の版つき（`ArrEwiConsCarryLemmas`）を `consSRVF` に寄せること（今は系の `enumr_each_cons_stopsETXSGV` を使う）
