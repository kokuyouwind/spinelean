# ブロックの値が外の状態を読む inject（2026-12-12）

## 背景

docs/decisions/2026-12-12-inject-break-state.md の `injectO_brkS` は、ブロックが状態を変えてよいが、ブロックの値 `g m x` は
途中の値と要素だけで決まる形だった。ふつうの Ruby では、ブロックが書き換えた外の変数をブロックの値が読むことがある
（`n = 0; xs.inject(0) { |a, x| n += 1; break a if x > u; a + n * x }`）。そのときブロックの値は何番目の要素かで変わる。

## 決めたこと

意味論は変えていない。補題と仕様を足した。

- `InjectBreakLemmas.injBrkI`・`injBrkCntI`: 番号つきの畳み込みと数。`j` 番目の要素ではブロックの値を `g j m x` にする
- `injectO_brkSI`: `injectO_brkS` と同じ状態の約束 `I j` で、ブロックの値を `g i m ys[i]` にした形。外の状態は `I i` が決めるので、
  番号 `i` で値を書けば足りる（状態そのものを `g` に渡す形にはしない。約束 `I` が状態を1つに決めない場合でも、値は番号で書ける）
- `injLoop_brkS`・`injectO_brkS` は `g` が番号によらない場合（`injBrkI_const`・`injBrkCntI_const`）の系にして、証明の重複を消した
  （主張は変えていない）。使われなくなった `injBrk_ok_none` は消した（`injBrkI_ok_none` が代わる）

仕様は tests/programs/inject_break_read_state.rb（`Specs/InjectBreakReadState`）に書いた。

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `weighted_until_call` | `n = 0; xs.inject(0) { \|a, x\| n += 1; break a if x > u; a + n * x }` | `u` 以下が続くあいだ、`j` 番目に `j + 1` の重みをつけた和 `wsum 1 (xs.takeWhile (· ≤ u))` |
| `prefix_total_call` | `s = 0; xs.inject(0) { \|a, x\| s += x; break a if s > u; a + s }` | 先頭からの和の列 `prefs xs` のうち `u` 以下が続くあいだの和 |
| `weighted_until_neg_call` | `n = 1; xs.reduce { \|a, x\| n += 1; break a if x < 0; a + n * x }` | 空なら nil、そうでなければ先頭と、2つ目から負でない要素が続くあいだの重みつきの和 |

`prefix_total` のブロックの値は要素を直接読まず、外の変数 `s` だけを読む。`capG u Q` の `Q j` は `xs` の先頭 `j + 1` 個の和
（ブロックが `s` を書き換えたあとの値）。初期値なしの `reduce` の約束は「環境の `n` が `j - 1 + 1`」（`j = 0` と `j = 1` で同じ 1）にした。
CRuby・Spinel・意味論の出力は一致した。
