# Math の sin・cos・ldexp・frexp・引数2つの log と定数（2026-12-15）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）に従い、
docs/coverage/features.md で対応率が 0% だった Math を広げる。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従った。
並行したスレッドが先に `Math.sqrt`・`exp`・`log`・`log2`（docs/decisions/2026-12-15-math-functions.md、`MathOps.lean`）を入れたので、
ここではその続きを同じ定め方で足す（このスレッドでも同じ4つを書いていたが、main の実装に揃えて重なりを除いた）。

## 足すもの

| 書き方 | 読み方（`harness/ast.rb`） | 意味論 |
| --- | --- | --- |
| `Math.sin(x)`・`Math.cos(x)` | `nil.%math("sin", x)` など | 正しく丸めた値（下の定め方）。±0 の sin は ±0、cos は 1.0。無限大・NaN は NaN |
| `Math.log(x, b)` | `nil.%math("log", x, b)` | CRuby の `rb_math_log`: x、b の順に定義域を確かめ（負なら `Math::DomainError`）、x が 0 なら b が 0 で NaN・ほかは -Infinity、b が 0 なら -0.0、ほかは `log2(x) / log2(b) + 0.0 / log2(b)`（log2 は `MathOps.log2`） |
| `Math.ldexp(x, n)` | `nil.%math("ldexp", x, n)` | `x · 2^n` を丸めた値。n は `NUM2INT`（Float は切り捨て、int に収まらなければ RangeError、nil・String などは TypeError） |
| `Math.frexp(x)` | `[nil.%math("frexp", x), nil.%math("%frexp_exp", x)]` | `[仮数, 指数]`（0・無限大・NaN の指数は 0） |
| `Math::PI`・`Math::E` | Float のリテラル `3.141592653589793`・`2.718281828459045` | |

引数は `MathOps` の `mathArg`（Float はそのまま、2^53 以下の Integer は Float に、nil・true・false・String は TypeError）。
`ldexp` は C の引数の評価の順（右から。`ldexp(Get_Double(x), NUM2INT(n))`）どおり、指数の変換の例外が先（CRuby 4.0.4 で実測）。

`frexp` は Array を返すので、ヒープを使わない `evalSendMore` では作れない。`ast.rb` が2つの呼び出しの配列に読み、引数を2回
評価するので、引数はリテラル・定数・ローカル変数（2回評価しても同じもの）だけにした。

`ast.rb` は Math の関数の引数の数を決める（log は1つか2つ、ldexp は2つ、ほかは1つ）。

## sin・cos の値の定め方

`MathOps` の exp・log・log2 と同じく、真の値を正しく丸めた値とし、丸めの境目から 1/16 ULP より近いときは意味論の対象外にする。
glibc 2.39 の sin・cos の誤差の上限は sysdeps/ieee754/dbl-64/s_sin.c の先頭の注記で約 0.55 ULP（経路ごとの最大は 0.548）で、
1/2 + 1/16 より小さい。ランダムな値で対象外になる割合は約 13%。

真の値は固定小数点の区間で囲む（`MathTrigOps.lean`）。π は Machin の公式 `16 atan(1/5) - 4 atan(1/239)`、sin・cos は
`x = k · π/2 + r` に分けた Taylor 級数で、作業の精度に `|x|` の桁を足す（大きな x の `k · π/2` の誤差と、小さな x の相対精度のため）。
区間を広げた両端の丸めが同じならその値、区間が 1/256 ULP より狭いのに境目をまたげば対象外、どちらでもなければ精度を 2 倍にする
（128 桁から 4096 桁まで）。この計算は意味論の定義の一部で、信頼する基盤ではない（誤りは差分テスト harness/math_more_check.rb で見つける）。

`tan`（0.62、乱択の試しで測った値）・`atan`・`asin`・`acos`・`atan2`（同じく乱択）・`hypot`（0.95）・`cbrt`（CRuby は glibc の
`cbrt` にニュートン法を1回かける）・双曲線関数（2 ULP）・`erf`・`gamma` は、根拠のある上限がないか 1 ULP に近いので入れない。

## Spinel

Spinel（lib/spinel_rt.h・src/codegen_call_module.c）も同じ libm を呼ぶ。違うのは2つで、非公開 Artifact「Spinel バグ報告の下書き」に
下書きした（reports/2026-12-15-math-log-base-ldexp.md、束 T59）:

- `Math.log(x, b)` を `log(x) / log(b)` で計算する（CRuby は `log2(x) / log2(b)`）。`Math.log(1000, 10)` が CRuby は 3.0、
  Spinel は 2.9999999999999996
- `Math.ldexp(x, n)` の n を `(int)` に変換するだけで、int に収まらない n を RangeError にしない（`Math.ldexp(1.0, 2**31)` が 0.0）

意味論は CRuby に合わせ、差分テストの Spinel の側からは外す（tests/programs/math_spinel_bugs.rb）。

## 足さないもの

- 上で入れない関数と `log10`・`log1p`・`expm1`
- `Math.frexp` のリテラル・定数・ローカル変数でない引数

凍結した定理の主張は変えていない。
