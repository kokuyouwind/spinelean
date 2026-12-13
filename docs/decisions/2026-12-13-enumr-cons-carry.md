# `each_cons` で窓の2番目より後ろの値をブロックが書き換えて次の窓に持ち越す（2026-12-13）

## 背景

docs/decisions/2026-12-13-enumr-cons-head-mutate.md で、窓の先頭の値（`s[0]`）の配列をブロックが書き換えてよい `each_cons` の約束を作った。
2番目より後ろの値（`s[1]` など）は次の窓にも入るので、書き換えると次の窓が受ける値が変わる。これまでの約束（`enumr_each_cons_stopsETXSG`）は、
中の Enumerator が渡した値の関係 `Rin` が窓をまたいで変わらないことを前提にしていたので、この形は書けなかった。

## 決めたこと

意味論は変えていない。新しい補題を足し、これまでの補題は変えていない。

- 値の関係に **版** をつけた（`Rv j i M H v`: 窓を `j` 個回したあとの、`i` 番目の値の関係）。中の Enumerator は `i` 番目の値を、その値が最初に入る
  窓の番号 `i + 1 - n` の版で渡す。`j` 番目の窓のブロックは、窓の2番目より後ろの値の関係を版 `j` から版 `j + 1` に進める
- その約束を `ChunkStopsETXSG` の `SR` で言う `consSRV Rv L H H'` を作った。前半は、呼び出しより後ろで窓の配列より前の番地は、窓の中の値の配列
  （`consWin`）のほかは変わらないこと。後半は、窓の `t` 番目（`0 < t`）の値で、ヒープの先頭 `L'` 個で版 `j` の関係が成り立っていれば、書き換えた
  ヒープの先頭 `L'` 個で版 `j + 1` の関係が成り立つこと。`SR` は窓の番号を受け取らないので、後半は「どの `j` についても」の形にした。
  `each_with_index` の値 `[x, 番号]` は番号を持つので、利用者は番号から `j` を決められる
- `enumr_each_cons_stopsETXSGV`（新しい `EnumrConsCarryLemmas`）: 中の `%each_pack` が版つきの値を渡す `ChunkStopsETXM` なら、`each_cons(n) { ... }` は
  `ChunkStopsETXSG`（`SR` が `consSRV`、渡す窓は `heldConsLRV`）。証明は `enumr_each_cons_stopsETXSG` を写し、窓を回したあとの値の関係を、ブロックが
  返した `consSRV` の後半から作る。ブロックの不変条件 `J` に、その回の値の関係（`Extra`）を足して `cons_blk_stepEQH` を通した
- 配列・Range の `each_with_index` に当てはめた（新しい `ArrEwiConsCarryLemmas`）。版つきの値 `ewiCR cv len`（版 `j` の `i` 番目の値は `[cv j i, i]`）。
  `consSRV_ewiCR_set1` は、ブロックが窓の2番目の値の配列だけを書き換えたときの `consSRV`
- 仕様は tests/programs/ewi_cons_carry.rb（`Specs/EwiConsCarry`）。ブロックが `s[1][0] = s[0][0] + s[1][0]` で前からの和を書き込んでいく。
  CRuby と意味論で一致する。固定した版の Spinel は `each_with_index` の Enumerator に `each_cons` を重ねた呼び出しを受けつけない（`spinel-refuses`）

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `arr_ewi_cons_carry_count_call` | `xs.each_with_index.each_cons(k).count { \|s\| s[1][0] = s[0][0] + s[1][0]; s[1][0] > t }` | 前からの和 `preSum vf (j + 1)` が `t` より大きい窓の数 |
| `range_ewi_cons_carry_index_call` | `(lo..up).each_with_index.each_cons(k).find_index { … }`（同じブロック） | そういう最初の窓の位置（`breakIdxVal`） |
| `arr_ewi_cons_carry_any_call` | `xs.each_with_index.each_cons(k).any? { \|s\| break nil if s[1][0] < 0; … }` | `breakPredVal`（2番目の元の値が負の窓が先なら nil） |

`break` で抜ける `any?` は、`break` の回に版を進める必要がないので、`B := False` にして、配列が元のままであることを `Q`・`T` に持たせた。

## 残したこと

- Hash の `each_with_object`・`each_with_index` で、窓の中の組の配列（`s[0][0][1] = x`）を書き換える形。`consWin` は窓の中の値の配列だけを許すので、
  組の配列まで広げるには、値が持つ番地の集まりを値の関係に持たせる必要がある
- これまでの `enumr_each_cons_stopsETXSG` を新しい補題の系にすること。`consSR` は窓の先頭の値の書き換えを許すが、`consSRV` の後半を
  それから出すには値の番地どうしが別であることが要る（版のない関係では言えない）ので、別の補題のまま残した
