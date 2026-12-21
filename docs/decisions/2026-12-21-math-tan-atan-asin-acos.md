# Math.tan・atan・asin・acos に対応する（2026-12-21）

ユーザーの方針（対応するクラス・メソッドを広げる並行の作業。範囲はおすすめで決めてよい）に従い、docs/coverage/features.md で
40% だった Math を広げる。

## 選んだ関数

CRuby 4.0.4 と Spinel はどちらも glibc 2.39 の libm を呼ぶ。`Math.hypot`・`atan2`（docs/decisions/2026-12-18-math-hypot-atan2.md）と
同じ定め方（真の値を正しく丸めた値。真の値が丸めの境目から 1/8 ULP より近ければ意味論の対象外）が成り立つのは、glibc の誤差が
1/2 + 1/8 = 0.625 ULP より小さい関数だけ。残りの関数の誤差を、BigDecimal 4.0.1 の BigMath（50 桁）を真の値として測った
（ランダムな引数 2 万個ずつ。tan・atan は広い範囲、asin・acos は [-1, 1] と 0 の近く）。

| 関数 | 測った最大の誤差 | 0.625 ULP を超えた数 |
| --- | --- | --- |
| tan | 0.523 ULP | 0 / 20000 |
| atan | 0.506 ULP | 0 / 20000 |
| asin | 0.504 ULP | 0 / 20000 |
| acos | 0.504 ULP | 0 / 20000 |
| expm1 | 0.733 ULP | 141 / 20000 |
| log10 | 1.395 ULP | 34 / 20000 |

200 個ずつの予備の測定で、cbrt（1.30）・sinh（0.94）・cosh（0.91）・tanh（1.29）・asinh（1.19）・acosh（1.02）・atanh（0.96）・
log1p（0.70）・erf（0.73）・erfc（1.51）・gamma（3.92）・lgamma（1.34）も 0.625 ULP を超えた。そこで tan・atan・asin・acos の4つを入れる。
glibc が 2021 年に tan・atan・asin・acos の遅い経路を外したときの議論（libc-alpha の「Remove remaining slow paths from math functions」、
glibc の bug 15267）でも、外した後の誤差の最大は acos 0.523・asin 0.516・atan 0.523・tan 0.612・atan2 0.524 ULP と測られ、上限は
tan 0.62 などと書かれた。tan の上限が 0.62 なので、sin・cos の 1/16 ULP ではなく atan2 と同じ 1/8 ULP の余白をとる。
上限は乱択の測定によるので、意味論の値が CRuby と違う引数が見つかる余地は残る。差分テスト harness/math_more_check.rb で探す。

## 足すもの

| 書き方 | 意味論（`Eval.lean` の `mathSend1`・`mathInvTrig`、計算は `MathInvTrigOps.lean`） |
| --- | --- |
| `Math.tan(x)` | ±0 はそのまま、無限大・NaN は NaN。ほかは `x = k · π/2 + r` に分けて `sin r / cos r` か `-cos r / sin r` を区間の割り算で囲む |
| `Math.atan(x)` | ±0 はそのまま、±∞ は ±π/2、NaN は NaN。ほかは `atan2(x, 1)`（`FloatRat.atan2Nz`） |
| `Math.asin(x)` | NaN は NaN、`|x| > 1`（±∞ を含む）は `Math::DomainError`、±0 はそのまま、±1 は ±π/2。ほかは `atan2(m, √(4^k - m²))`（`x = m · 2^-k`） |
| `Math.acos(x)` | NaN は NaN、`|x| > 1` は `Math::DomainError`、±0 は π/2、1 は 0.0、-1 は π。ほかは `atan2(√(4^k - m²), m)` |

π/2・π は最も近い double（`floatHalfPi`・`floatPi`。glibc の値と同じ）。引数は Math のほかの関数と同じ `mathArg`。
asin・acos の平方根は `2^q` 倍した整数の平方根の `⌊⌋` と `⌊⌋ + 1` で挟み、両端の `atan2` の区間を合わせる。
これらの計算は意味論の定義の一部で、信頼する基盤ではない（誤りは差分テストで見つける）。

## 意味論の対象外

- 真の値が丸めの境目から 1/8 ULP より近い引数（ランダムな引数でおよそ 4 分の 1）。例: `Math.asin(0.5)`（π/6 は境目から 0.017 ULP）・`Math.atan(0.5)`（0.091 ULP）
- 上の表で入れなかった関数

Spinel は同じ libm を呼び、テストプログラムと差分テストの範囲で CRuby と同じ出力だった。テストプログラム tests/programs/math_tan_atan_asin_acos.rb。
