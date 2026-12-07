# 回数の多い Float の終わりのない `step`

docs/decisions/2026-12-07-float-step-limit.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`ofInt_isFinite_iff`**・`ofInt_isFinite_lim`・`ofInt_big` | 整数 `n` を倍精度にした値が有限なのは `|n| < 2^1024 - 2^970`（`floatIntLimit`）のときちょうど。越えると符号つきの無限大（`FloatStepLimitLemmas.lean`） |
| **`intToFloat_lt_inf_iff`** | 整数 `n` を倍精度にした値が正の無限大より小さいのは `n < 2^1024 - 2^970` のときちょうど |
| `round_big`・`roundedBig_facts`・`big_k`・`round_big_lt`・`round_big_ge`・`pack_finite_big` | `2^970` 以上の整数の丸めの形と、境目の両側の指数 |
| **`float_step_inf_breaks_lim`**・**`int_float_step_inf_breaks_lim`** | 終わりのない Float の `step` の `break` で抜ける形の、回数 `N`（と Integer の受け手）の前提を境目まで広げた形 |
| **`float_step_inf_count`**・`fstepNext_inf_lim` | ブロックが一度も抜けなければ、終わりのない Float の `step` はブロックをちょうど `2^1024 - 2^970` 回呼んで受け手を返す |
| `Specs.EndlessWithIndex.float_over_call_lim`・`float_under_call_lim`・`int_float_over_call_lim` | `endless_with_index.rb` の `float_over`・`float_under`・`int_float_over` の、回数（と受け手）の前提を境目まで広げた形 |

## 主張の変更

変えていない。旧 `float_step_inf_breaks_fin`・`int_float_step_inf_breaks`・`Specs.EndlessWithIndex.float_over_call_fin`・
`float_under_call_fin`・`int_float_over_call` は主張をそのまま残し、新しい形の系にした。

## 意味論の範囲

変えていない。CRuby の `ruby_float_step` は添字を `long` で数えるので、終わりのない Float の `step` は `2^63` 回でその添字があふれる
（未定義動作）。意味論は自然数で数えて `2^1024 - 2^970` 回で終わる。実際には起きない回数なので差分テストでは見えない。
