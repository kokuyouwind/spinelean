# begin ... end while の値を使う形

docs/decisions/2026-12-11-do-while-value.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`doWhileM_inv_next_eq`**・`doWhileLoop_of_inv_next` | `begin ... end while` の不変条件（本体の直前の状態）。本体の1回が成功か `next` で条件へ進むか、`break w` で抜けて `Q w` なら、値 `w` で終わり `Q w`（`DoWhileStep`、`DoWhileNextLemmas.lean`） |
| **`Specs.DoWhileValue.first_hit_call`** | `first_hit(n, d)`（`x = (begin ... end while i < n)` で `d` の倍数で `break i`）は `0 < d` なら `d ≤ max n 1` のとき `d`、ほかは `nil` を返す（`tests/programs/do_while_value.rb`） |
| **`Specs.DoWhileValue.last_square_call`** | `last_square(n)`（`x = begin i += 1; i * i end while i < n`。修飾子の while が代入にかかるのでふつうの while）は `n = 0` なら `-1`、ほかは `n * n` を返す |
| `Specs.DoWhileValue.hit_cond`・`hit_step`・`sq_cond`・`sq_step` | 仕様の補題（条件と本体の1回） |

## 主張の変更

凍結した主張も、既存の補題の主張も変えていない（新しい補題を足しただけ）。

## 意味論の範囲

意味論は変えていない。`spinel-sem lean-src` が文の並び（`a; b`）を式の位置でも読める Lean のコードに書くようにした（書いた
`Code` と翻訳の一致は、これまでどおりファイルごとの `Code.«m_eq»` が証明する）。テストプログラム `tests/programs/do_while_value.rb`
を足した（CRuby・Spinel・意味論が一致）。

## 信頼する基盤

変更なし。
