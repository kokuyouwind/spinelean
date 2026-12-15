# Math の sin・cos・ldexp・frexp・引数2つの log と定数

docs/decisions/2026-12-15-math-module.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`mathSend_sin_zero`**・`mathSend_cos_zero`・`mathSend_sin_inf` | `Math.sin(±0.0)` は ±0.0、`Math.cos(±0.0)` は 1.0、無限大の sin は NaN（`MathMoreLemmas.lean`） |
| **`mathSend2_ldexp_order`**・`mathSend2_ldexp_range` | `ldexp` は指数の変換の例外が先、int に収まらない指数は RangeError |
| `mathSend2_log_zero` | `Math.log(0.0, 0.0)` は NaN、`Math.log(2.0, 0.0)` は -0.0 |
| `evalSend_math2`・`mathSend2_ldexp`・`mathSend_frexp` | `nil.%math` の引数2つの形と、具体的な値 |

## 主張の変更

変えていない。

## 意味論の範囲

`Math.sin`・`cos`・`log(x, b)`・`ldexp`・`frexp` と `Math::PI`・`Math::E`（`mathSend` の残りを `mathSend1`、引数2つを `mathSend2`、
数値の計算は `MathTrigOps.lean`）。sin・cos は正しく丸めた値で、丸めの境目から 1/16 ULP より近い値は対象外。`Math.frexp` の
リテラル・定数・ローカル変数でない引数は読まない。テストプログラム tests/programs/math_funcs.rb・math_spinel_bugs.rb（spinel-bug）、
ランダムな差分テスト harness/math_more_check.rb（make check の math-more-check）。

## 信頼する基盤

`harness/ast.rb` が `Math.sin(x)` などを `nil.%math("f", x, ...)` に、`Math.frexp(x)` を2つの呼び出しの配列に、`Math::PI`・
`Math::E` を Float のリテラルに読み、関数ごとの引数の数を確かめる（このファイルで Math を定義していないときだけ）。意味論の sin・cos が
CRuby・Spinel と一致する根拠に、glibc 2.39 の注記の誤差の上限が入る（docs/trust-boundary.md）。
