# Float の定数と、Math の残りを見送る理由（2026-12-16）

ユーザーの方針（2026-12-02「実装範囲はおすすめで進めてよい」）に従い、Math の続きと Float の定数を広げた。

## 足すもの: Float の定数

`harness/ast.rb` が `Float::K` を CRuby 4.0.4 の値のリテラルか式に読む（`Math::PI` と同じ方式。意味論・Eval.lean は変えない）。

| 定数 | 読み方 |
| --- | --- |
| `INFINITY` | Float のリテラル `1e400`（倍精度で +Infinity に丸まる） |
| `NAN` | `0.0 / 0.0` |
| `EPSILON`・`MAX`・`MIN` | `2.220446049250313e-16`・`1.7976931348623157e+308`・`2.2250738585072014e-308` |
| `DIG`・`MANT_DIG`・`RADIX`・`MAX_EXP`・`MIN_EXP`・`MAX_10_EXP`・`MIN_10_EXP` | 整数のリテラル（15・53・2・1024・-1021・308・-307） |

ファイルが `Float` を自分で定義しているときは、ふつうの `A::B` として扱う。CRuby・Spinel・意味論の出力が一致することは
`tests/programs/float_consts.rb` で確かめた。`harness/spinelean_hints.rb` と入門の文書にあった「`Float::INFINITY` は書けない」という例は
`File::SEPARATOR` に替えた。

## 足さないもの: tan・atan・atan2・hypot・cbrt・log10 ほか

値を「正しく丸めた値」と定めるには、glibc の誤差の上限が 1/2 + 4/64 ULP（約 0.5625）より小さいという根拠が要る。
glibc 2.39 のソースと libm-test-ulps で確かめた結果:

| 関数 | 根拠 | 判断 |
| --- | --- | --- |
| tan | s_tan.c の注記「max ULP of ~0.619 based on random sampling」。経路ごとに 0.62 | 乱択の試しだけ、かつ 0.5625 を超える |
| atan・atan2 | s_atan.c・e_atan2.c の注記「~0.523」「~0.524 based on random sampling」。経路ごとの最大は 0.56 | 乱択の試しだけ。0.56 は境界すれすれで、証明ではなく標本 |
| hypot | e_hypot.c の注記「expected ULP is ~0.792 or ~0.948 if FMA」 | 0.5625 を超える |
| cbrt・log10・asin・acos・双曲線関数・erf・gamma | libm-test-ulps で 1〜9 ULP | 超える |

乱択の試しだけが根拠のものは見送る（前の決定 2026-12-15-math-module.md と同じ）。ほかに、無限大・ゼロ・NaN など値がちょうど決まる
入力だけを意味論に入れる案もあるが、`Math.tan(2.0)` のような典型の呼び出しは対象外のままで、`Eval.lean` を変えて約40分のビルドを払う割に
対応できる呼び出しが増えないので、このスレッドでは入れない。

## Spinel

Spinel でも `Float::INFINITY` などの定数は CRuby と同じ値になった（差分なし）。新しい下書きはない。

凍結した定理の主張は変えていない。
