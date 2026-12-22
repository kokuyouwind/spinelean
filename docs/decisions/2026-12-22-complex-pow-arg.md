# Complex の arg・polar と `**`、整数と Float が混ざる Complex（2026-12-22）

ユーザーの方針（対応するクラス・メソッドを広げる並行の作業。範囲はおすすめで決めてよい）に従い、docs/coverage/features.md で
86.1% だった Complex と、Spinel モードで対象外だった `Float#i`・`to_c` を広げた。基準は CRuby 4.0.4（complex.c）と
Spinel 3e1072e301（lib/sp_format.c）。

## arg・angle・phase・polar: `atan2` と `atan` の余白を 1/16 ULP にする

`Complex(1, 2).arg` の真の値は丸めの境目から 0.0765 ULP で、これまでの余白 1/8 ULP では対象外だった。余白は「1/2 + 余白」が
libm の誤差の上限より大きければよいので、関数ごとに上限を確かめて `atan2` と `atan` だけ 1/16 ULP に縮めた。

| 関数 | glibc 2.39 のソースの注記の最大 | 測った最大（libquadmath を真の値に、1億個） | 余白 |
| --- | --- | --- | --- |
| atan2 | 0.56 ULP（e_atan2.c の経路ごとの注記） | 0.5224 ULP | 1/16（上限 0.5625） |
| atan | 0.56 ULP（s_atan.c の経路ごとの注記） | 0.5206 ULP | 1/16（上限 0.5625） |
| tan | 0.62 ULP（2026-12-21-math-tan-atan-asin-acos.md） | — | 1/8 のまま |
| asin・acos | 縮められるほどの上限を確かめていない | — | 1/8 のまま |
| hypot | — | 0.566 ULP（2026-12-16-complex-polar-float-rat.md） | 1/8 のまま |

asin・acos は `atan2` と同じ区間の計算を使うが、余白は `FloatRat.decide8`（1/8）、`atan2`・`atan` は `atanMargin`（1/16）に分けた。
`Math.atan2`・`Math.atan` も同じ部品なので、`Math.atan(2.0)`・`Math.atan2(2.0, 4)` も対象に入る。

固定した Spinel の `Complex#abs` は `hypot` になったので（前の版は `sqrt(x * x + y * y)`）、Spinel モードも同じ値にした。

## `**`（`rb_complex_pow`）

| 指数 | 手順 |
| --- | --- |
| 正確な 0（Integer・Rational の 0、部分がどちらも 0 の Complex） | `(1+0i)` |
| Integer（分母が 1 の Rational、虚部が正確な 0 で実部が Integer の Complex を含む） | 1 なら自分。角が π/4 の倍数なら `complex_pow_for_special_angle`（累乗を1回だけ計算し、方向は `dir * n mod 8`）。ほかは 2 乗のくり返し（負の指数は先に逆数） |
| Integer でない実数 | `polar(abs ** w, arg * w)` |
| Complex | `polar(exp(w.re * log r - w.im * θ), θ * w.re + w.im * log r)` |

`polar(x, y)` は `f_complex_polar_real` と同じく、x か y が 0、y が π・π/2・3π/2 の double のときは `cos`・`sin` を通さない。
途中の `hypot`・`atan2`・`log`・`exp`・`pow`・`cos`・`sin` はどれも余白つきの値なので、どれか1つでも境目に近ければ対象外になる。
`Complex(1, 2) ** Complex(3, 4)` は `cos` の値が境目から 0.0027 ULP で、対象外のまま（docs/coverage/features.md の試し書き）。

Spinel は Integer だけの部分なら CRuby と同じ値だが、Float の部分があると指数の下の桁から掛け、負の指数は最後に逆数にする
（`sp_complex_pow`。最後の桁や部分の型が CRuby と違う）。意味論の Spinel モードはこの手順を写した（内部のメソッド
`Integer#%spinel` でモードを分ける）。

これまでの `**` には、分母が 1 の Rational を Integer にしてしまう誤りがあった
（`Complex(Rational(1, 2), 0) ** -4` は CRuby では `((16/1)+(0/1)*i)`、意味論は `(16+0i)`）。手順を complex.c に合わせて直った。

## 整数と Float が混ざる Complex（Spinel モード）

2026.10.25 の Spinel は部分の型を CRuby と同じに保たず、-0.0 の虚部の表示も違ったので、Spinel モードでは対象外にしていた。
3e1072e301 は部分ごとに型の印を持ち、CRuby と同じ値になる（480 個のランダムな式のうち、違いは 17 個で、どれも下に書いた形）。そこで、
片方だけが Float の Complex（`2.5.i`・`2.5.to_c`）、-0.0 の部分、Float の部分がある割り算の制限を外した。

残る違い:
- `+`・`*` の中で Integer の 0 と -0.0 を足すと、CRuby は -0.0、Spinel は 0.0。Spinel モードでは対象外（`cpxFAddE`）
- Integer の部分の 0 の符号を変えると、Spinel は中で -0.0 を持ち、`arg` や Float との積に符号が出る（`Complex(-5, 0).conj.arg`）。
  意味論は CRuby と同じ値を返す（Spinel の誤りとして下書きにした）

## 意味論の対象外

- 丸めの境目に近い値、部分が NaN・無限大になる計算、Rational を部分にする Complex（Spinel モード）
- 逆数で部分がアンダーフローする負の累乗、`Integer ** Complex`・`Float ** Complex`
- `sort { |v| v }` のように比較として一貫しないブロック。CRuby の結果は libc の `qsort_r` が呼ぶ組と順で決まり、言語の仕様として
  決まっていないので写さない（docs/decisions/2026-12-13-array-rest.md の方針のまま）
- `Set#compare_by_identity`。同じ値かどうかの判定を Set のすべてのメソッドと `==` で切り替える必要があり、リテラルの String の
  同一性も意味論にない（Spinel は別々に評価した同じ String のリテラルを1つの要素に数え、CRuby と違う）

## 確かめ方

テストプログラム tests/programs/complex_pow.rb（CRuby・Spinel・意味論が一致）と、`**` の指数を広げた harness/complex_more_check.rb。
