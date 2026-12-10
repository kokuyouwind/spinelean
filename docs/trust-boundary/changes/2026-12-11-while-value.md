# 段階207: while の値を使う形と until の中の next

docs/decisions/2026-12-11-while-value.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.WhileValue.first_multiple_v_call`** | `first_multiple_v(n, d)`（`r = while ... end` で、倍数でない数を `next` で飛ばし最初の倍数を `break i`）は `0 < d` なら `d ≤ n` のとき `d`、ほかは `nil` を返す（`tests/programs/while_value.rb`） |
| **`Specs.WhileValue.odd_sum_until_call`** | `odd_sum_until(n)`（`until i >= n` の中で偶数を `next` で飛ばして奇数を足す）は `((n + 1) / 2)^2` を返す |
| `Specs.WhileValue.mult_cond`・`mult_step`・`until_cond` | 仕様の補題（条件と本体の1回） |

## 主張の変更

凍結した主張も、既存の補題の主張も変えていない（新しい補題を足しただけ）。

## 意味論の範囲

意味論は変えていない。`spinel-sem lean-src` が while を式の位置でも読める Lean のコードに書くようにした（書いた `Code` と
翻訳の一致は、これまでどおりファイルごとの `Code.«m_eq»` が証明する）。テストプログラム `tests/programs/while_value.rb` を足した
（CRuby・Spinel・意味論が一致）。

## 信頼する基盤

変更なし。
