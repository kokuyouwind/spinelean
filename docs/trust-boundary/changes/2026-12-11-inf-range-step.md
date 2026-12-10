# 端が Float の無限大の Range の step と、端が負の無限大の Range

docs/decisions/2026-12-11-inf-range-step.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `floatStepSize_stepInfEnd_excl`・`floatStepSize_stepInfEnd_any` | 終わりが幅の向きの無限大なら、端を含むかによらず `ruby_float_step_size` は無限大 |
| **`range_step_inf_breaks`** | `(a..INF).step(s) { ... }`（幅が負なら `(a..-INF)`）は、ブロックが `break v` で抜ければ `v` を返す。渡す値は `i * s + a` |
| **`each_negInf_empty`** | `(a..-INF).each { ... }` はブロックを呼ばずに Range を返す |
| `frangeCover_neginf` | `(-INF..b).cover?(n)` は `n <= b`（`...b` なら `n < b`） |
| `PosStep`・`NegStep`（`.facts`） | 幅が正（負）の有限の値なら、0 でも無限大でもなく向きが決まり、終わりは幅の向きの無限大 |
| `gt_float_int`・`lt_float_int`・`ordGt_swap`・`ordLt_swap` | Float と Integer の `>`・`<` を `cmpIntFloat` で書く |
| **`Specs.InfRangeStep.first_over_call`・`first_over_excl_call`** | `(a..inf).step(d)`・`(a...inf).step(d)` の値のうち、はじめて `lim` を越える値を返す |
| **`Specs.InfRangeStep.first_over_quarter_call`・`first_over_half_call`** | 幅が Float の `(0.5..inf).step(0.25)`・`(a..inf).step(0.5)` で同じ |
| **`Specs.InfRangeStep.first_under_call`** | 幅が負の `(a..ninf).step(d)` の値のうち、はじめて `lim` を下回る値を返す |
| **`Specs.InfRangeStep.neg_cover_call`・`neg_include_excl_call`** | `(ninf..b).cover?(x)` は `x <= b`、`(ninf...b).include?(x)` は `x < b` |
| **`Specs.InfRangeStep.neg_each_count_call`** | `(a..ninf).each` で数えると 0 |
| `Specs.InfRangeStep.negOne_eval`・`div_zero_neginf` | `-1.0 / 0` が負の無限大になること |

## 主張の変更

凍結した主張も、既存の補題の主張も変えていない（新しい補題を足しただけ）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/inf_range_step.rb` を足した（CRuby と意味論が一致。Spinel は
`(a..inf).step(0.5)` と `(a..ninf).step(-2)` で違う。下書き2件）。

## 信頼する基盤

変更なし。
