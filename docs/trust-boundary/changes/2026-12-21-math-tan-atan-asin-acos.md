# Math.tan・atan・asin・acos

docs/decisions/2026-12-21-math-tan-atan-asin-acos.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`mathSend_tan_zero`**・**`mathSend_tan_inf`** | `Math.tan(±0.0)` は ±0.0、無限大の tan は NaN（MathInvTrigLemmas.lean） |
| **`mathSend_inv_trig_zero`** | ±0.0 の atan・asin は ±0.0、acos は π/2 |
| **`mathSend_asin_acos_domain`** | 絶対値が 1 より大きい有限の値の asin・acos は `Math::DomainError` |
| **`mathSend_inv_trig_inf`**・**`mathSend_inv_trig_one`** | atan(±∞) は ±π/2、asin・acos の ±∞ は `Math::DomainError`、asin(±1)・acos(±1) の値 |

## 主張の変更

変えていない。

## 意味論の範囲

`Math.tan`・`atan`・`asin`・`acos` を足した（`Eval.lean` の `mathSend1`・`mathInvTrig`、計算は `MathInvTrigOps.lean`）。
真の値を正しく丸めた値で、丸めの境目から 1/8 ULP より近ければ意味論の対象外。glibc 2.39 の誤差を BigMath と比べて測った最大は 0.52 ULP。
テストプログラム tests/programs/math_tan_atan_asin_acos.rb、ランダムな差分テスト harness/math_more_check.rb に4つの関数を足した。

## 信頼する基盤

`harness/ast.rb` の `MATH_FUNCTIONS` に `tan`・`atan`・`asin`・`acos`（引数1つ）を足した（`Math.f(x)` を `nil.%math("f", x)` に読む）。
