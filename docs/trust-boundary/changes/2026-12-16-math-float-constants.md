# Float の定数に対応する

docs/decisions/2026-12-16-math-float-constants.md

## 補題と定理

新しい定理はない。

## 主張の変更

凍結した定理の主張は変えていない。

## 意味論の範囲

意味論（Eval.lean）は変えていない。`harness/ast.rb` が `Float::INFINITY`・`NAN`・`EPSILON`・`MAX`・`MIN`・`DIG`・`MANT_DIG`・`RADIX`・
`MAX_EXP`・`MIN_EXP`・`MAX_10_EXP`・`MIN_10_EXP` をリテラルか式（`1e400`・`0.0 / 0.0`）に読む。Math の tan・atan・atan2・hypot・cbrt・log10 などは、
glibc の誤差の上限の根拠が乱択の試しだけか 0.5625 ULP を超えるので入れない（決定の記録の表）。

## 信頼する基盤

Ruby ソース → 意味論の AST の読み替え（`harness/ast.rb`）に定数の表が増えた。値は CRuby 4.0.4 の実測と一致することを
`tests/programs/float_consts.rb` の差分テストで確かめる。
