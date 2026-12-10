# 段階206: 終わりが Float の無限大の Range の each

docs/decisions/2026-12-11-inf-range-fuel.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `frangeNext_posInf` | 終わりが正の無限大の Range の繰り返しは、端を含むかによらず `a + i` を渡し続ける |
| **`each_posInf_stops`** | `(a..INF).each { ... }` は、ブロックが `N` 回目までに例外か `break` で抜ければそこで終わる |
| **`each_posInf_outOfFuel`** | `(a..INF).each { ... }` は、ブロックが上限より前のどの回でも成功すれば上限で尽きる（`.outOfFuel`） |
| **`Specs.InfRangeHit.count_to_inf_call`・`count_to_inf_excl_call`** | `a ≤ m` なら `m - a + 1` を返す（`tests/programs/inf_range_hit.rb`） |
| **`Specs.InfRangeHit.count_to_inf_outOfFuel`・`count_to_inf_excl_outOfFuel`** | `m < a` なら、どの繰り返しの上限でもその上限で尽きる（意味論でも終わらない） |
| `Specs.InfRangeHit.div_zero_inf`・`cmpIntFloat_inf` | `1.0 / 0` が正の無限大になること、Integer と無限大が比べられること |

## 主張の変更

凍結した主張も、既存の補題の主張も変えていない（新しい補題を足しただけ）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/inf_range_hit.rb` を足した（CRuby・Spinel・意味論が一致）。

## 信頼する基盤

変更なし。
