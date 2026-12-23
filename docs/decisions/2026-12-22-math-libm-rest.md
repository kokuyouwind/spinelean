# Math の双曲線関数・cbrt・log10・log1p・expm1・erf・erfc・gamma・lgamma に対応する（2026-12-22）

ユーザーの方針（対応するクラス・メソッドを広げる並行の作業。範囲はおすすめで決めてよい）に従い、docs/coverage/features.md で
52% だった Math の残りを広げる。

## これまでの定め方では入らない

`Math.sin` などの意味論は「真の値を正しく丸めた値。真の値が丸めの境目から近ければ対象外」（docs/decisions/2026-12-15-math-functions.md）で、
glibc の誤差が 1/2 + 余白 ULP より小さいことを使う。残りの関数は glibc 2.39 の誤差が 0.7〜4 ULP あり、
真の値からは CRuby の値が決まらない（docs/decisions/2026-12-21-math-tan-atan-asin-acos.md の測定）。

## 選んだ定め方

glibc の計算の手順（fdlibm。Sun のゆるいライセンスで、著作権の表示を `MathLibmOps.lean` と THIRD_PARTY_NOTICES.md に置いた）を
`Float.Model` の四則・平方根・fma で写し、**glibc が返しうる値がどれも、真の値を正しく丸めた値と同じになるときだけ値を決める**
（`Libm.settle`）。ほかは意味論の対象外にする。

「正しく丸めた値と同じとき」に限るのは2つの理由による。

- Spinel は引数がリテラルなら gcc が定数に畳み、MPFR で正しく丸めた値になる。実行時に libm を呼んだ値と違うことがある
- 値の意味を「真の値を丸めたもの」と言えるので、仕様の証明で使いやすい（`mathSend_expm1_nearest`）

glibc の値が1つに決まらない所は、ありうる値を全部並べる。

| 理由 | 扱い |
| --- | --- |
| expm1・log1p・sinh・tanh には FMA を使う版と使わない版があり、CPU で選ばれる | 両方を計算する |
| 内側で呼ぶ exp・log は、正しく丸めた値とは限らない（誤差は 1/2 + 2/64 ULP まで） | 丸めの境目に近ければ両側の値で計算する |
| cbrt（glibc の版は LGPL なので写さない） | 真の値の前後 4 ULP のどこから始めても、CRuby と Spinel がその後に行うニュートン法の1段が正しい値を返すときだけ決める |

真の値は、尺度 `2^-p` の整数の区間で囲んで求める（`MathRealOps.lean`）。囲みの両端が同じ Float に丸まれば、それが正しく丸めた値になる。

## 足すもの

| 書き方 | 特別な値 | ほかの引数 |
| --- | --- | --- |
| `sinh`・`tanh`・`asinh`・`cbrt`・`expm1`・`erf` | ±0 はそのまま、±∞ は極限の値 | 上の定め方 |
| `cosh`・`erfc` | ±0 は 1.0、±∞ は極限の値 | 上の定め方 |
| `acosh` | x < 1 は `Math::DomainError`、1 は 0.0 | 上の定め方 |
| `atanh` | `|x| > 1` は `Math::DomainError`、±1 は ±∞ | 上の定め方 |
| `log10`・`log1p` | 定義域の外は `Math::DomainError`、`log10(0)`・`log1p(-1)` は -∞ | 上の定め方 |
| `gamma` | ±0 は ±∞、負の整数と -∞ は `Math::DomainError`、172 以上は ∞ | 1〜23 の整数は CRuby の表どおり階乗ちょうど。ほかは対象外 |
| `lgamma` | `[値, 符号]`。±∞・±0 は `[∞, ±1]`、-∞ は `Math::DomainError` | 正の有限の値は上の定め方。負の有限の値は対象外 |

`Math.lgamma(x)` は `frexp` と同じく、`harness/ast.rb` が2つの内部の呼び出しの配列に読む（x はリテラル・定数・ローカル変数だけ）。

整数でない引数の gamma を入れないのは、glibc の `tgamma` が LGPL で写せず、誤差も約 4 ULP あるため。

## 確かめ方

- glibc 2.39 のソースから expm1・log1p・sinh・tanh の2つの版をビルドし、写す手順がシステムの libm と同じことを、それぞれ 2000 万個の引数で確かめた（不一致 0）
- Lean の実装を、関数ごとに約1万個（合計 14 万個）のランダムな引数で libm（FMA のあり・なし）と mpmath の真の値に比べた（不一致 0）
- その引数のうち意味論の対象外になった割合: erf 3%・log1p 5%・log10 6%・expm1 7%・acosh 9%・tanh 11%・atanh 13%・asinh 17%・cosh 19%・sinh 21%・erfc 25%・cbrt 39%・lgamma 50%・gamma 89%
  （引数の選び方で変わる。lgamma と gamma は負の数や整数でない数を含む）
- ランダムな差分テスト harness/math_more_check.rb に 14 個の関数を足した。テストプログラムは tests/programs/math_libm_rest.rb

## 見つけた Spinel のバグ

`Math.gamma(n)` の n が 13 以上の整数で、引数が実行時に決まるとき、階乗ちょうどにならない（`Math.gamma(13)` が 479001599.99999994）。
CRuby は 1〜23 を表で返すが、Spinel は `tgamma` をそのまま呼ぶ。tests/programs/math_gamma_spinel_bugs.rb。
