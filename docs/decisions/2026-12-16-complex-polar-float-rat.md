# Complex の abs・arg・polar と、Float の to_r・rationalize、Float を部分にする Complex（2026-12-16）

ユーザーの方針（並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる。実装範囲はおすすめで進めてよい）に沿って、
2026-12-15 の Rational・Complex（docs/decisions/2026-12-15-rational-complex.md）の「入れなかったもの」を入れた。基準は CRuby 4.0.4
（complex.c・rational.c・numeric.c）。

## 入れたもの

| クラス | メソッド |
| --- | --- |
| Float | `to_r`（正確な分数。NaN・無限大は FloatDomainError）、`rationalize`（引数なし。`rb_flt_rationalize`）、`to_c`・`i` |
| Complex | `abs`・`magnitude`・`arg`・`angle`・`phase`・`polar`、`fdiv`、`coerce`、`**` の負の Integer の指数 |
| Complex の部分 | Float（Integer・Rational・Float を混ぜてよい）。`+ - * / quo fdiv`・`==`・`abs2`・`conj`・`-@`・`to_s`・`inspect` など既存のメソッドが Float の部分でも動く |
| Rational | `**` の指数が Float か分母が 1 でない Rational（`self.to_f ** 指数`。結果は Float） |

## 部品（`lean/SpinelSem/FloatRatOps.lean`）

- **`rationalize`**: CRuby の `rb_flt_rationalize`。値を `f · 2^n`（`f` は 53 ビットの整数。非正規化数も `frexp` のとおり正規化する）に分け、
  区間 `[(2f-1)/2^(1-n), (2f+1)/2^(1-n)]` でいちばん簡単な分数を連分数展開で求める（`nurat_rationalize_internal`）。ランダムな
  2 万個の Float（非正規化数・巨大な値・負の値を含む）で CRuby と一致した。引数つきの `rationalize(eps)` は Float の算術が絡むので対象外
- **`hypot`（`Complex#abs`）**: `√(x² + y²)` は整数の平方根で正確に求まる。glibc 2.39 の `hypot` は正しく丸めない（200 万組で正しい丸めからの
  差が最大 0.566 ULP）ので、`MathOps` の `exp`・`log` と同じ方針で「正しく丸めた値。ただし丸めの境目から 1/8 ULP より近ければ意味論の対象外」
  にした。`hypot(3, 4) = 5.0` のように正確に表せる値は境目から 1/2 ULP 離れているので、かならず決まる。30 万組で対象外は 9%、不一致は 0
- **`atan2`（`Complex#arg`）**: 同じ方針。真の値を固定小数点の級数（`atan` は `c = k/4` の近くに引き寄せて `atan(c) + atan(w)`、`π` は Machin の式）で
  精度を 128 ビットから 4096 ビットまで上げながら囲む（Ziv の方法）。0 や軸上（`atan2(0, x)`・`atan2(y, 0)`）は C の特別な値。
  19 万組で不一致は 0（境目の 1/32 ULP まで広げても不一致は出なかった。1/8 は余裕をみた値）

## Float を部分にする Complex

実部・虚部は Integer・Rational・Float のどれでもよく（CRuby は部分の型を保つので、`Complex(1.5, 2) + Complex(1, 1)` は `(2.5+3i)`）、
意味論の `Complex#initialize` が Float の部分を通す。complex.c と同じ値になるように、次を写した:

- `f_add`・`f_sub`: Integer の 0 を足す・引くときは相手をそのまま返す（`-0.0 + 0` が `-0.0` のままになる。符号つきの 0 の表示 `1-0.0i` も `f_signbit` と同じ）
- `f_divide`: Complex が相手なら Smith の方法（`|c| > |d|` なら `r = d/c`）。Float の部分がなければ分母が 1 の Rational を Integer にする。
  実数が相手なら各部分を `quo`（`/`）か `fdiv` で割る。Integer・Rational だけのときは前と同じ値になる
- `**`: Integer の指数で、部分が Integer・Rational のときだけ。虚部が 0・実部が 0・それ以外で手順を分け、「それ以外」は `while (--n)` の 2 乗のくり返し
  （`rb_complex_pow`）。負の指数は `Complex(1, 0) / self` の累乗。Float の部分の累乗は意味論の対象外（CRuby 4.0 は特別な角度の近道があり、
  丸めの順が変わりうる）
- `abs`: 実部か虚部が 0 ならもう一方の絶対値（Float の部分があれば Float に）、そうでなければ `hypot(re.to_f, im.to_f)`

NaN・無限大の部分は意味論の対象外にした（`NaN*i` の表示と `safe_mul` の規則が増えるので）。Spinel モードでは、実部と虚部のどちらかだけが
Float の Complex を意味論の対象外にする（Spinel は Complex の部分の型の印の扱いが CRuby と違い、`Complex(1.5, 2) * 2` が `(3.0+4.0i)`、
CRuby は `(3.0+4i)`）。

## 入れなかったもの（意味論の対象外）

- `rationalize` の引数、`Complex#rationalize`、Complex の部分に NaN・無限大、Float の部分の Complex の `**`
- `Complex#**` の Rational・Float・Complex の指数、`Complex.polar`・`Complex.rect`・`Complex.rectangular`
- `Float#to_r`・`rationalize` の結果が Spinel の int64（分子・分母が 2^63 以上）に入らないもの

## `harness/ast.rb`（信頼する基盤）

- `x.rationalize` は引数がないときだけ読む（`Float#rationalize(String)` が引数の `abs` を問い合わせるので、引数つきも読むと `abs` をトップレベルに
  定義できなくなる。tables-check）
- Float の `to_r` を開ける（`rationalize` は表の方法で足したので入れていない）組み込みのクラスの名前の表（`OPEN_CLASSES["Float"]`）に足した

## テスト

- `tests/programs/complex_polar.rb`・`float_to_r.rb`: CRuby・Spinel・意味論の 3 者が一致
- `harness/complex_more_check.rb`（`make complex-more-check`）: ランダムな差分テスト。部品は `lean` の scratch で CRuby の `Float#rationalize`・
  `Math.hypot`・`Math.atan2` と大量に比べた（上のとおり）
