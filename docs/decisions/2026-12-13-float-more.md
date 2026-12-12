# Float の残りのメソッド（2026-12-13）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）に従い、
docs/coverage/features.md の Float の未・一部の項目のうち、配列・Rational・Complex を作らずに値を返せるものを1つのまとまりで足す。
Integer の同じ名前のメソッド（docs/decisions/2026-12-13-int-more.md）と並ぶ。範囲はユーザーの「実装範囲はおすすめで進めてよい」
（2026-12-02）に従って決めた。

## 足すもの

| メソッド | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| `eql?(y)` | y が Float で `x == y`（`0.0.eql?(-0.0)` は true、NaN は false、Integer は false） | `rb_float_eql` |
| `===(y)` | `==` と同じ | `flo_eq` |
| `between?(lo, hi)`・`clamp(lo, hi)` | Comparable の `cmp_between`・`cmp_clamp`（Integer と共通の `numBetweenE`・`numClampE`。x が端と等しければ x、比べられない NaN は ArgumentError） | compar.c |
| `real`・`conj`・`conjugate` | 自分 | `numeric_real` ほか |
| `imag`・`imaginary` | Integer の 0 | `numeric_imaginary` |
| `real?` | true | `numeric_real_p` |
| `angle`・`arg`・`phase` | NaN は自分、符号のビットが立っていれば（`-0.0` を含む）`Math::PI`、ほかは Integer の 0 | `float_arg` |
| `numerator`・`denominator` | 正確な値を約分した分数の分子・分母。NaN と無限大は自分と 1 | `rb_float_numerator` ほか |
| `truncate(nd)` | 符号のビットが立っていれば `ceil(nd)`、そうでなければ `floor(nd)` | `flo_truncate` |
| `round(d)`・`floor(d)`・`ceil(d)`・`truncate(d)`（d が Float） | 0 の方向に切り捨てた桁数（`NUM2INT`）で丸める。ただし `round` が 15 桁以上の有理数の経路に入ると TypeError（`rb_flo_round_by_rational` が元の Float の桁数を読み直す）。NaN・無限大の d は意味論の対象外 | `flo_ndigits` |

`between?`・`clamp` の比べ方は Integer のもの（`intCmpE`・`intBetweenE`・`intClampE`）を、受け手を `Value` にして
Float と共通にした（`numCmpE`・`numBetweenE`・`numClampE`。Integer の値は変わらない）。

## 足さないもの

- `divmod`・`coerce`・`rect`・`rectangular`・`polar`: 配列を作る（ヒープに置く）。Integer の配列を返すメソッドと同じ形で別に足す
- `to_r`・`rationalize`・`to_c`・`i`: Rational・Complex は意味論にない
- `**`: 結果が C の `pow` の値で、意味論に正確な定義がない（libm の丸めに依存する）

## Spinel との差

Spinel（固定版）の `Float#numerator`・`denominator` は分数を int64 で作る（`sp_float_to_rational`）。

- 分子が `2^63 - 1` を超える値（`1.0e20` など、整数の値の大きな Float）は、`numerator` も `denominator` も `RangeError`。
  CRuby は多倍長の分子と分母 1 を返す。意味論の Spinel モードはこれを写した（`floatRatPartE`）
- 約分した分母が `2^63` 以上の小さな値（`5.0e-324` など）は、近い分数を探して違う値を返す（`5.0e-324.denominator` が 1）。
  意味論の Spinel モードでは対象外

どちらも非公開 Artifact「Spinel バグ報告の下書き」に下書きした（reports/2026-12-13-float-rational-int64.md）。

ほかに試した範囲（0.0・-0.0・無限大・NaN・非正規化数・最大の値と、ランダムなビット列の倍精度）では、Spinel は CRuby と同じ値と
例外を返した（harness/float_more_check.rb）。

凍結した定理の主張は変えていない。
