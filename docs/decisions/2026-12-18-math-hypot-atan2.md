# Math.hypot・Math.atan2 に対応する（2026-12-18）

Complex#abs・Complex#polar のために作った、余白つきで正しく丸めた hypot と atan2（`FloatRat.hypot`・`FloatRat.atan2Nz`。
docs/decisions/2026-12-16-complex-polar-float-rat.md）を、`Math.hypot(x, y)`・`Math.atan2(y, x)` にも使った。

- 引数は `Math.sqrt` などと同じく Integer・Float・Rational を Float にし、ほかは TypeError（`mathArg`）。CRuby と同じく2つ目の引数を先に変換する
- 無限大・NaN・符号つきの 0 は C の hypot・atan2（IEEE 754 の付録 F）の決まりどおりに場合を分けた（`mathHypotE`・`mathAtan2E`）。
  π/4・3π/4 は最も近い double のビット列（`floatQuarterPi`・`floatThreeQuarterPi`）
- それ以外は正しく丸めた値。真の値が丸めの境目に近すぎて（1/8 ULP の余白の中）決められないときは意味論の対象外。
  libm の結果は正しく丸めた値とは限らないので、境目の近くは CRuby と違いうる（そこは対象外にして写さない）

## 意味論の対象外

- 丸めの境目に近い値（例: `Math.atan2(2.0, 4)`）
- `tan`・`asin` など、ほかの関数（正しく丸めた値との差の上限が libm で決まっていない）

テストプログラム tests/programs/math_hypot_atan2.rb。
