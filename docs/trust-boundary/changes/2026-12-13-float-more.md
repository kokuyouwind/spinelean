# Float の残りのメソッド

docs/decisions/2026-12-13-float-more.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`floatRat_reduced`** | `numerator`・`denominator` の分数は約分されていて、分母は2の冪（`dvd_two_pow`） |
| **`evalSend_float_between`**・**`evalSend_float_clamp`** | Float の端の `between?`・`clamp` は `<=>` の結果で決まる（`numCmpE_float`。NaN は `numCmpE_float_nan` の ArgumentError） |
| `evalSend_float_numerator_cruby`・`evalSend_float_denominator_cruby` | CRuby モードの `numerator`・`denominator` は `floatRat` の分子・分母 |
| `evalSend_float_real` ほか | `real`・`conj`・`conjugate`・`imag`・`imaginary`・`real?`・`angle`・`eql?`・`truncate(nd)` を `evalSend` に当てた形 |
| **`ratio_call`**（`Specs/FloatMore.lean`） | `x.clamp(0.0, 1.0)` は NaN でない x を 0.0 から 1.0 の間に収めた値（x が端と等しければ x）。ほかに tests/programs/float_more.rb 全体の出力 |

Integer の `between?`・`clamp` の補題（`evalSend_int_clamp`・`evalSend_int_between`）は、比べ方を Float と共通にした
`numCmpE`・`numBetweenE`・`numClampE` について証明し直した（主張は同じ）。

## 主張の変更

変えていない。

## 意味論の範囲

Float の `eql?`・`===`・`between?`・`clamp`・`real`・`conj`・`conjugate`・`imag`・`imaginary`・`real?`・`angle`・`arg`・`phase`・
`numerator`・`denominator`・`truncate(nd)` と、桁数に Float を渡す `round`・`floor`・`ceil`・`truncate`（`floatSendMore`）。
NaN・無限大の桁数、数でない端の `between?`・`clamp`、Spinel モードの分母が 2^63 以上の `numerator`・`denominator` は意味論の対象外。
テストプログラム tests/programs/float_more.rb・float_rational_int64.rb・spinel_bug_float_denominator_tiny.rb、
ランダムな差分テスト harness/float_more_check.rb（make check の float-more-check）。

## 信頼する基盤

`harness/ast.rb` の `OPEN_CLASSES` の Float に上の名前を足した（`SENDS` にはもとからある）。
