# 数や nil に、数でない値や Rational・Complex を渡す呼び出し（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-numeric-edges.md](../../decisions/2026-12-25-numeric-edges.md)。

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.MeterStatus.program_output` | `tests/programs/meter_status.rb` 全体の出力（2つのモードで同じ） |
| `no_limit`・`text_limit`・`symbol_limit` | `status(reading, limit)` は、どんな Float の reading でも、limit が nil・String・Symbol なら `:unknown` |

公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

変えていない。前提も足していない。

## 意味論の範囲

前は意味論の対象外で止まり、いまは値か例外になる形。一覧は決定の記録の 1 にある。
`Rational(5, 2).floor(nil)` の値は、誤っていたので変わった（決定の記録の 2）。

## 信頼する基盤

変えていない。
