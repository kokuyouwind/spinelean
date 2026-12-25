# 乱数の値を、外から渡す入力から作る（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-random-input.md](../../decisions/2026-12-25-random-input.md)。

## 補題と定理

`lean/SpinelSem/Specs/RandomDeal.lean`（`tests/programs/random_deal.rb`）。公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

| 定理 | 内容 |
| --- | --- |
| `program_output` | 引数なしで起動したときの、ファイル全体の出力 |
| **`program_output_input`** | 4枚のカードの 24 通りの混ぜ方のどれでも、配った手札に抜けも重なりもない |

## 主張の変更

なし。`ProgramInput` に、既定値が空の欄 `random` を足した。いまある `programWith` は `random` を読まない。

## 意味論の範囲

`Eval.lean` は変更なし。値で結果が変わりうる `rand`・`Random`・`shuffle`・`sample` を読めるようになった。

## 信頼する基盤

- **本物の乱数がどの値を出しても、その値を作る整数の列がある、という前提**。どの値がどのくらい出やすいかは、何も言わない
- 同じ種から同じ順に同じ取り出し方をすれば同じ値になること。CRuby と Spinel のそれぞれの中で成り立つ
- 値が1通りしかない取り出し方が、列を進めないこと
- `harness/library_sources/random.rb` の、整数から値を作る式と例外

確かめているのは `harness/random_value_check.rb`（`make check` の `random-value-check`）と `tests/programs/random_seeds.rb`。前者は CRuby だけで、
Spinel の値そのものとは比べていない。
