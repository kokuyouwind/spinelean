# Math の sqrt・exp・log・log2（2026-12-15）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）に従い、
docs/coverage/features.md で対応率が 0% の Math から、値を決められる関数を足す。範囲はユーザーの「実装範囲はおすすめで進めてよい」
（2026-12-02）に従って決めた。

## CRuby と Spinel がすること

どちらも C の `sqrt`・`exp`・`log`・`log2` を呼ぶ。引数は Float、Integer（Float にする）。nil・true・false・String は
TypeError（`can't convert C into Float`）。負の値（`sqrt`・`log`・`log2` で -∞ を含む）は `Math::DomainError`
（`Numerical argument is out of domain - sqrt`）。`Math.sqrt(-0.0)` は 0.0（CRuby も Spinel も）、`Math.log(0)` は -Infinity。
Spinel はここまで CRuby と同じ出力だった（差分テストで確かめた）。

## 値の定め方（docs/decisions/2026-12-15-float-pow.md と同じ方式）

- `sqrt`: IEEE 754 が正しく丸めると決めているので、正確な値を round-to-nearest-even で丸める。仮数を 130 ビット以上にして
  整数の平方根を取り、割り切れなければ端数ありの印をつけて丸める（`MathOps.sqrtPos`）。
- `exp`・`log`・`log2`: glibc 2.39 の誤差の上限は 0.511・0.519・0.547 ULP で、正しく丸めるとは決まっていない。
  意味論は真の値を正しく丸めた値とし、真の値が丸めの境目から 1/16 ULP より近いときは意味論の対象外にする
  （境目から 0.047 ULP より遠い値は、誤差 0.547 ULP 以下の実装ならかならず正しく丸める）。真の値は `FloatPowOps.lean` の
  `lnFix`・`expEnd` を使い、精度を 128 桁から 4096 桁まで上げて区間で囲む（Ziv の方法）。`log2` は `ln x / ln 2` を区間で割る。
  この計算は意味論の定義の一部で、信頼する基盤ではない（誤りは差分テストで見つける）。

ランダムな値では `exp`・`log`・`log2` の呼び出しの 6% ほどが対象外になる。

## 読み方

`harness/ast.rb` は `Math.f(x)`（f は sqrt・exp・log・log2、引数は1つ、ファイルで Math を定義していないとき）を
`nil.%math("f", x)` に読む。引数が違う形（`Math.log(x, base)`）は読まない。

## 足さないもの

- `log10`: glibc の `log10` は誤差が 2 ULP ほどの古い実装で、正しく丸めた値と一致しない
- `cbrt`・`hypot`・三角関数・双曲線関数・`erf`・`gamma` など: glibc が正しく丸めず、値を決める計算が重い
- `Math.log(x, base)`: CRuby の底の扱いを写していない
- `Math::PI`・`Math::E`
- 2^53 を超える Integer の引数（CRuby の Bignum は別の経路）

凍結した定理の主張は変えていない。
