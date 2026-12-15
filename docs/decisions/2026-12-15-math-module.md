# Math モジュールの関数（2026-12-15）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）に従い、
docs/coverage/features.md で対応率が 0% のクラスのうち、意味論の根っこ（値の種類・ヒープ・評価の規則）を変えずに足せる
Math を選んだ（Time・StringIO は新しい値の種類か `require` が要り、Rational・Complex は並行のスレッドが扱う）。
範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 足すもの

| 書き方 | 読み方（`harness/ast.rb`） | 意味論 |
| --- | --- | --- |
| `Math.sqrt(x)` | `nil.%math("sqrt", x)` | 負なら `Math::DomainError`、±0 は 0.0、ほかは正しく丸めた平方根（IEEE 754 の `sqrt`） |
| `Math.exp(x)`・`Math.sin(x)`・`Math.cos(x)` | `nil.%math("exp", x)` など | 正しく丸めた値（下の定め方） |
| `Math.log(x)`・`Math.log2(x)` | 同上 | 負なら `Math::DomainError`、±0 は -Infinity、1 は 0.0、2 の累乗の log2 はちょうどの整数、ほかは正しく丸めた値 |
| `Math.log(x, b)` | 同上 | CRuby の `rb_math_log`: `log2(x) / log2(b) + 0.0 / log2(b)`（x が 0 なら b が 0 で NaN、ほかは -Infinity。b が 0 なら -0.0） |
| `Math.ldexp(x, n)` | 同上 | `x · 2^n` を丸めた値。n は `NUM2INT`（Float は切り捨て、int に収まらなければ RangeError、nil・String などは TypeError） |
| `Math.frexp(x)` | `[nil.%math("frexp", x), nil.%math("%frexp_exp", x)]` | `[仮数, 指数]`（0・無限大・NaN の指数は 0） |
| `Math::PI`・`Math::E` | Float のリテラル `3.141592653589793`・`2.718281828459045` | |

引数は CRuby の `rb_num_to_dbl` と同じく、Float はそのまま、Fixnum の範囲の Integer は double に丸め、nil・true・false・
String・Symbol・Array などは `TypeError`（`can't convert nil into Float` など）。Bignum とオブジェクト（Rational を含む）は
意味論の対象外。`ldexp` は C の引数の評価の順（右から）どおり、指数の変換の例外が先（CRuby 4.0.4 で実測）。

`frexp` は Array を返すので、ヒープを使わない `evalSendMore` では作れない。`ast.rb` が2つの呼び出しの配列に読み、引数を2回
評価するので、引数はリテラル・定数・ローカル変数（2回評価しても同じもの）だけにした。

## 値の定め方

CRuby と Spinel はどちらも C の libm（この環境では glibc 2.39）を呼ぶ。`sqrt`・`ldexp`・`frexp` は IEEE 754 で値が1つに決まる。
`exp`・`log`・`log2`・`sin`・`cos` は正しく丸めるとは決まっていないので、`Float#**`（docs/decisions/2026-12-15-float-pow.md）と
同じく、意味論は「真の値を正しく丸めた値。ただし真の値が丸めの境目から margin/64 ULP より近ければ対象外」と定める。
glibc 2.39 の sysdeps/ieee754/dbl-64 の注記にある誤差の上限と margin:

| 関数 | 誤差の上限（注記） | margin | 対象外になる割合の目安 |
| --- | --- | --- | --- |
| exp | 0.511 ULP（fma なしで 0.513） | 1/64 | 3% |
| log | 0.520 ULP | 2/64 | 6% |
| log2 | 0.547 ULP（fma なしで 0.550） | 4/64 | 13% |
| sin・cos | 約 0.55 ULP（s_sin.c の先頭の注記。経路ごとの最大は 0.548） | 4/64 | 13% |

誤差の上限が `1/2 + margin/64` より小さいので、意味論が値を返す呼び出しでは glibc の値と一致する。
`tan`（0.62、乱択の試しで測った値）・`atan`・`asin`・`acos`・`atan2`（同じく乱択）・`hypot`（0.95）・`cbrt`（CRuby は glibc の
`cbrt` にニュートン法を1回かける）・`log10`・`sinh` などの双曲線関数（2 ULP）・`erf`・`gamma` は、根拠のある上限がないか
1 ULP に近いので入れない。

真の値は固定小数点の区間で囲む（`MathOps.lean`）。`ln` と `exp` は `FloatPowOps.lean` のもの、π は Machin の公式
`16 atan(1/5) - 4 atan(1/239)`、sin・cos は `x = k · π/2 + r` に分けた Taylor 級数で、作業の精度に `|x|` の桁を足す
（大きな x の `k · π/2` の誤差と、小さな x の相対精度のため）。区間を margin だけ広げた両端の丸めが同じならその値、
区間が 1/256 ULP より狭いのに境目をまたげば対象外、どちらでもなければ精度を 2 倍にする（128 桁から 4096 桁まで）。
この計算は意味論の定義の一部で、信頼する基盤ではない（誤りは差分テスト harness/math_check.rb で見つける）。

## Spinel

Spinel（lib/spinel_rt.h・src/codegen_call_module.c）も同じ libm を呼び、DomainError のメッセージも同じ。違うのは2つで、
非公開 Artifact「Spinel バグ報告の下書き」に下書きした（reports/2026-12-15-math-log-base-ldexp.md）:

- `Math.log(x, b)` を `log(x) / log(b)` で計算する（CRuby は `log2(x) / log2(b)`）。`Math.log(1000, 10)` が CRuby は 3.0、
  Spinel は 2.9999999999999996
- `Math.ldexp(x, n)` の n を `(int)` に変換するだけで、int に収まらない n を RangeError にしない（`Math.ldexp(1.0, 2**31)` が 0.0）

意味論は CRuby に合わせ、差分テストの Spinel の側からは外す（tests/programs/math_spinel_bugs.rb）。

## 足さないもの

- 上の表で入れない関数、`log1p`・`expm1`・`exp2`・`log10`
- Bignum の引数（CRuby の `get_double_rshift` は 2^1024 以上の Bignum の log をずらして計算する）と Rational・Complex の引数
- `Math.frexp` のリテラル・定数・ローカル変数でない引数

凍結した定理の主張は変えていない。
