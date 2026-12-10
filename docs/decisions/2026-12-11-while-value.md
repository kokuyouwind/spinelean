# while の値を使う形と until の中の next（2026-12-11）

## 背景

docs/decisions/2026-12-11-while-next.md の次の候補に、「`x = while ... end` を `lean-src` で読めるようにする」と
「`until` の中の `next` の仕様の例」を残した。意味論の `whileM` は while の値（`break` の値か、条件が偽になって抜けたときの nil）を
返すが、`spinel-sem lean-src` が読める Lean のコード（`Code`）を書くとき、while を式の位置では「while in expression position」で
止めていた。そのため `r = while ... end` を書いたファイルは `bin/spinelean add` できなかった。

## 決めたこと

- `SpinelRun.lean` の `exprCode` で、`whileLoop`・`doWhile` を文の位置と同じ `whileM (do ...) (do ...)`・`doWhileM ...` に書く。
  `(← ...)` の中に複数行の do ブロックが入るが、本体の字下げは文の位置と同じ。書いた `Code` が翻訳 `denote` と一致することは、
  これまでどおりファイルごとの `Code.«m_eq»` が証明するので、信頼する基盤は増えない。
- `a; b` を式の位置に置く形（`.seq`）は今回も読まない（Ruby の書き方では `x = (a; b)` などで、まだ例がない）。
- 意味論は変えない。
- 仕様の例は `tests/programs/while_value.rb`。
  - `first_multiple_v(n, d)`: `r = while i < n ... next if i % d != 0; break i; end`。`0 < d` なら、`d ≤ n` のとき `d`、ほかは
    `nil` を返す（`first_multiple_v_call`）。while の値を `whileM_inv_next_eq` の `Q` で言う。while の中では `i` にしか代入しない
    ので、環境の並びは1通りになる。
  - `odd_sum_until(n)`: `until i >= n` の中で偶数を `next` で飛ばす。読み取りが `while !(i >= n)` にするので、条件の補題
    `until_cond` だけ足し、本体の1回は `Specs.WhileNext.sum_step` を使う（`odd_sum_until_call`）。

## Spinel との差

なし。`while_value.rb` は CRuby・Spinel・意味論が一致した。

## 次の候補

- `begin ... end while c` の値を使う形（`x = begin ... end while c`）の仕様の例
- `slice_both` の `L < k` の場合（区切りが1つで大きさが組の数）を定理に含める
