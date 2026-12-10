# begin ... end while の値を使う形（2026-12-11）

## 背景

docs/decisions/2026-12-11-while-value.md の次の候補に、「`x = begin ... end while c` の値を使う形の仕様の例」を残した。
CRuby で確かめると、この書き方には2通りの読み方がある。

- `x = begin ... end while c` は、修飾子の while が代入の文全体にかかる。Prism の `WhileNode` は `begin_modifier` が立たない
  （述語の文が `BeginNode` でなく代入なので）。つまり「本体を先に1回」ではなく、ふつうの while（条件が先）で、本体は
  `x = begin ... end`。`break` で抜けると代入は起きない。
- `x = (begin ... end while c)` は、括弧の中が `begin ... end while c`（本体が先）で、その値（`break` の値か nil）が `x` に入る。

`harness/ast.rb` は `begin_modifier?` を見て `do_while` に読むので、どちらも CRuby どおりに読めていた。ただ、前者の本体
`begin i += 1; i * i end` は値の位置に文の並び（`.seq`）があり、`spinel-sem lean-src` が「`a; b` in expression position」で
止めていた。

## 決めたこと

- `SpinelRun.lean` の `exprCode` で、`.seq a b` を `(← (do ... ))` の形（文の並びの do ブロック）に書く。翻訳 `denote` の `.seq` は
  `do let _ ← a; b` なので、書いた `Code` は同じ形になる。一致はこれまでどおりファイルごとの `Code.«m_eq»` が証明するので、
  信頼する基盤は増えない。
- 意味論は変えない。
- 一般の補題 `DoWhileNextLemmas`: `begin ... end while` の本体が `next`・`break` で抜けてよい不変条件 `doWhileM_inv_next_eq`
  （本体の1回の約束を `DoWhileStep` にまとめた）。`doWhileM_of_inv` は値を nil に決めた形で、`break` の値を言えなかった。
- 仕様の例は `tests/programs/do_while_value.rb`。
  - `first_hit(n, d)`: `x = (begin i += 1; break i if i % d == 0 end while i < n)`。`0 < d` なら `d ≤ max n 1` のとき `d`、
    ほかは nil（`first_hit_call`）。本体が先なので `n = 0` でも `i = 1` を調べる。
  - `last_square(n)`: `x = begin i += 1; i * i end while i < n`。`n = 0` なら `-1`（本体を実行しない）、ほかは `n * n`
    （`last_square_call`）。

## Spinel との差

なし。`do_while_value.rb` は CRuby・Spinel・意味論が一致した。Spinel は `x = begin ... break ... end while c`（ふつうの while の
本体の `begin` の中の `break`）を「unsupported expression: BreakNode」で断るので、テストには入れていない。

## 次の候補

- `slice_both` の `L < k` の場合（区切りが1つで大きさが組の数）を定理に含める
- `x = (a; b)` のように、括弧の中の文の並びの値を使う形の例
