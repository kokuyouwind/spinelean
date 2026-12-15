# Math モジュールの関数

docs/decisions/2026-12-15-math-module.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`mathSend_sqrt_ok`** | 負でない値（NaN を含む）の `Math.sqrt` は例外を起こさず Float を返す（`MathLemmas.lean`） |
| **`mathSend_sqrt_neg`**・`mathSend_log_neg` | 負の値の `Math.sqrt`・`Math.log` は Math::DomainError |
| **`log2C_pow2`** | 2 の累乗 `2^j · 2^e` の `log2` はちょうど `e + j` |
| `mathSend_nil_arg` | nil を渡すと TypeError（`can't convert nil into Float`） |
| `mathSend_ldexp_order`・`mathSend_ldexp_range` | `ldexp` は指数の変換の例外が先、int に収まらない指数は RangeError |
| `evalSend_math` | `nil.%math("f", ...)` を `evalSend` に当てた形 |
| `sqrtC_two_bits`・`sqrtC_quarter_bits`・`mathSend_log2_1024`・`mathSend_ldexp`・`mathSend_frexp` | 具体的な値 |

## 主張の変更

変えていない。

## 意味論の範囲

`Math.sqrt`・`exp`・`log`（引数1つと2つ）・`log2`・`sin`・`cos`・`ldexp`・`frexp` と `Math::PI`・`Math::E`（`evalSendMore` の
`nil.%math` → `mathSend`、数値の計算は `MathOps.lean`）。exp・log・log2・sin・cos は正しく丸めた値で、丸めの境目から
margin/64 ULP（exp 1、log 2、log2・sin・cos 4）より近い値は対象外。Bignum・Rational などのオブジェクトの引数、
`Math.frexp` のリテラル・定数・ローカル変数でない引数、ほかの Math の関数は対象外。テストプログラム tests/programs/math_funcs.rb・
math_spinel_bugs.rb（spinel-bug）、ランダムな差分テスト harness/math_check.rb（make check の math-check）。

## 信頼する基盤

`harness/ast.rb` が `Math.f(x, ...)` を `nil.%math("f", x, ...)` に、`Math.frexp(x)` を2つの呼び出しの配列に、`Math::PI`・
`Math::E` を Float のリテラルに読む（このファイルで Math を定義していないときだけ）。意味論の exp・log・log2・sin・cos が CRuby・
Spinel と一致する根拠に、glibc 2.39 の注記の誤差の上限が入る（docs/trust-boundary.md）。
