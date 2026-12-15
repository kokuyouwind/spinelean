# Math の sqrt・exp・log・log2

docs/decisions/2026-12-15-math-functions.md

## 補題と定理

主な補題は `MathLemmas.lean`（`evalSend_math` など）。`MathOps.lean` は意味論の定義で、定理ではなくランダムな差分テストで支える。

## 主張の変更

変えていない。

## 意味論の範囲

`Math.sqrt`・`Math.exp`・`Math.log`（1 引数）・`Math.log2`（`mathSend`、値は `MathOps.lean`）。`sqrt` は正しく丸めた値。
`exp`・`log`・`log2` は正しく丸めた値で、丸めの境目から 1/16 ULP より近い値と 2^53 を超える Integer の引数は意味論の対象外。
定義域の外は `Math::DomainError`、nil・true・false・String は TypeError。テストプログラム tests/programs/math_functions.rb、
ランダムな差分テスト harness/math_check.rb（make check の math-check）。

## 信頼する基盤

`harness/ast.rb` が `Math.f(x)` を `nil.%math("f", x)` に読む。`exp`・`log`・`log2` が CRuby・Spinel と一致する根拠に、
glibc の誤差の上限（exp 0.511・log 0.519・log2 0.547 ULP。sysdeps/ieee754/dbl-64 の注記の値）が入る（docs/trust-boundary.md）。
