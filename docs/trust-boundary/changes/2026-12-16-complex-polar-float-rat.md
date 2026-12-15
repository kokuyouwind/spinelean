# Complex の abs・arg・polar と、Float の to_r・rationalize、Float を部分にする Complex

docs/decisions/2026-12-16-complex-polar-float-rat.md

## 補題と定理

新しい定理はない。評価の規則・Value・HeapObj は変えていない。メソッドの本体は `ratCpxTable`（意味論の式）と `floatSendMore` に足した。
`Complex#/`・`quo`・`**`・`+`・`*` は式の書き方が変わった（`f_add`・`f_sub` の近道、Smith の方法、`rb_complex_pow` の手順）。これらを名前で指す
定理・補題はない（`make check` の proofs で確認）。

## 主張の変更

凍結した定理の主張は変えていない。

## 意味論の範囲

- Float: `to_r`・`rationalize`（引数なし）・`to_c`・`i`
- Complex: `abs`・`magnitude`・`arg`・`angle`・`phase`・`polar`・`fdiv`・`coerce`・負の Integer の指数の `**`
- Complex の部分に Float（有限のものだけ。NaN・無限大は対象外）。Spinel モードでは実部・虚部の片方だけが Float のもの、`-0.0` の部分、
  Float の部分がある Complex どうしの割り算は対象外（Spinel の仕様差）
- Rational の `**` の指数が Float・Rational
- 既存の誤りの修正: 負の Rational を実部にもつ Complex の `inspect`（`((-3/2)+8.75i)`）、`Integer * Complex` は `Complex * Integer`
  と同じ手順（`rb_complex_mul(y, x)`）にした
- テストプログラム `tests/programs/complex_polar.rb`・`float_to_r.rb`。差分テスト `harness/complex_more_check.rb`（`make complex-more-check`）

## 信頼する基盤

- `harness/ast.rb`: `x.rationalize`（引数なし）を読む。`OPEN_CLASSES["Float"]` に `to_r`・`rationalize`
- 新しい部品 `lean/SpinelSem/FloatRatOps.lean`:
  - `rationalize` は CRuby の `rb_flt_rationalize` の写し（ランダムな 2 万個の Float で CRuby と一致）
  - `hypot`・`atan2`（`Complex#abs`・`arg`）は C の関数の値を「正しく丸めた値。ただし丸めの境目から 1/8 ULP より近ければ対象外」と定めた
    もの。glibc 2.39 の `hypot` は正しく丸めない（実測 0.566 ULP まで）が、`hypot` 30 万組・`atan2` 19 万組で不一致は 0。
    glibc の誤差の上限が 0.625 ULP より大きいと、この定めは崩れる（`MathOps` の `exp`・`log` と同じ種類の前提）
