# Math の双曲線関数・cbrt・log10・log1p・expm1・erf・erfc・gamma・lgamma

docs/decisions/2026-12-22-math-libm-rest.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`libm_settle_val`** | 値を決めたなら、それは真の値を囲む区間の丸めと同じで、並べた libm の候補もどれも同じ値（MathLibmLemmas.lean） |
| **`mathSend_expm1_nearest`** | 0 でない有限の x で `Math.expm1(x)` が値を返すなら、それは `e^x - 1` を囲む区間の両端を丸めた値 |
| **`mathSend_libm_zero`** | ±0 の sinh・tanh・asinh・atanh・cbrt・expm1・log1p・erf は ±0、cosh・erfc は 1.0、log10 は -∞ |
| **`mathSend_libm_domain`** | log10・acosh・atanh の定義域の外の有限の値は `Math::DomainError` |
| **`mathSend_gamma_fact`** | n が 1〜23 のとき `Math.gamma(n)` は `(n-1)!` |
| **`mathSend_lgamma_one_two`** | `Math.lgamma(1)`・`Math.lgamma(2)` の値と符号 |

区間（`MathReal.expm1I` など）が実数の `e^x - 1` を本当に囲むことは証明していない（Mathlib を使わないので実数の指数関数がない）。mpmath との比較で確かめた。

## 主張の変更

変えていない。

## 意味論の範囲

`Math.sinh`・`cosh`・`tanh`・`asinh`・`acosh`・`atanh`・`cbrt`・`log10`・`log1p`・`expm1`・`erf`・`erfc`・`gamma`・`lgamma` を足した
（`Eval.lean` の `mathLibmE`、計算は `MathRealOps.lean`・`MathLibmOps.lean`）。glibc の計算の結果が真の値を正しく丸めた値と同じになる引数だけ値を決める。
整数でない引数や 24 以上 171 以下の gamma と、負の有限の値の lgamma は意味論の対象外。

## 信頼する基盤

`harness/ast.rb` の `MATH_FUNCTIONS` に14個の関数を足し、`Math.lgamma(x)` を `[nil.%math("lgamma", x), nil.%math("%lgamma_sign", x)]` に読む。
意味論と CRuby の一致の根拠に、`MathLibmOps.lean` に写した手順が glibc 2.39 の手順と同じことが加わる（docs/trust-boundary.md に書いた）。
