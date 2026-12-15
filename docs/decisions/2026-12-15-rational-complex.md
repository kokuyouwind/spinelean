# Rational と Complex に対応する（2026-12-15）

ユーザーの方針（並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる）と、
「実装範囲はおすすめで進めてよい」（2026-12-02）に沿って、Rational と Complex を意味論に入れた。基準は CRuby 4.0.4
（rational.c・complex.c）。`docs/coverage/features.md` ではどちらも 0%（`Rational()`・`Complex()` が読めない）だった。
Value・HeapObj・Expr に構成子は足していない。評価の規則（`eval`）も変えていない。

## 持ち方

どちらも値オブジェクト（`.obj`。Regexp と同じ）。

| 値 | 形 |
| --- | --- |
| Rational | `.obj "Rational" [("@d", .int 分母), ("@n", .int 分子)]`。既約で、分母は正 |
| Complex | `.obj "Complex" [("@im", 虚部), ("@re", 実部)]`。部分は Integer か Rational |

メソッドは意味論の式で書いて、組み込みのメソッドの表（`builtinEnumTable` の最後の `ratCpxTable`）に置く。`Rational(a, b)`・
`Complex(a, b)` は `new "Rational"`・`new "Complex"` で、初期化（`Rational#initialize`）が CRuby の `nurat_s_convert` と同じ値
（既約、分母が正、分母 0 は ZeroDivisionError「divided by 0」）を作る。演算の結果も `new` で作る。
表示（`p`・`inspect`・`puts`・式展開）は `numObjInspect?`・`numObjToS?`（`(1/3)`・`1/3`・`(1+2i)`・`((1/2)-(1/3)*i)`）。

## 二項演算

- 左辺が Rational・Complex なら、`binopD` が左辺のメソッド（`Rational#+` など）を呼ぶ
- 左辺が Integer・Float で右辺が Rational・Complex なら、`binopD` が右辺の `%rop+` などを呼び、左辺を `Rational(左辺, 1)`
  （Float なら右辺を `to_f`）・`Complex(左辺, 0)` にして計算する（CRuby の `coerce` と同じ値）
- `harness/ast.rb` は、`Rational`・`Complex`・`to_r`・`to_c`・`quo`・`i` の呼び出しか `3r`・`2i` を含むプログラム（コメントは見ない）で
  `+ - * / % < <= > >= == !=` を `op_call` に、`-x` を `x.-@` に読む（Integer・Float どうしでは `binop`・`neg` と同じ値）

## 入れたもの

| クラス | メソッド |
| --- | --- |
| Kernel | `Rational(a)`・`Rational(a, b)`・`Complex(a)`・`Complex(a, b)`（引数は Integer・Rational）、リテラル `3r`・`2i`・`3ri` |
| Integer | `to_r`・`quo`・`i`・`to_c`（と、`x.-@` に読む `-x` のための Integer・Float の `-@`） |
| Rational | `numerator`・`denominator`・`+ - * / quo ** pow % modulo div divmod remainder fdiv`・`-@ +@`・`== <=> eql?`・`< <= > >= between? clamp`（Comparable）・`abs magnitude abs2 zero? nonzero? positive? negative? finite? infinite? integer? real? real imag imaginary conj conjugate rect rectangular arg angle phase polar`・`floor ceil round truncate`（桁数つきも）・`to_i to_int to_f to_r to_c i coerce to_s inspect` |
| Complex | `real imaginary imag rectangular rect`・`+ - * / quo`・`**`（0 以上の Integer）・`-@ +@ conjugate conj abs2`・`== != <=> eql?`・`real? integer? finite? infinite? zero? nonzero?`・`numerator denominator`・`to_i to_int to_f to_r to_c to_s inspect` |

手順は CRuby と同じ値になるように書いた:
- Rational の `round` は 0.5 を 0 から遠いほうへ（`nurat_round_half_up`）。桁数つきの丸めは `f_round_common`（`10 ** n` を掛けて丸め、
  割り戻す。n < 1 なら Integer）
- `%`・`modulo` は `self - o * self.div(o)`、`remainder` は Numeric#remainder の符号の直し
- Rational の `**` は Integer（と分母が 1 の Rational）の指数。負の指数は逆数の累乗、0 の負の累乗は ZeroDivisionError
- Complex の `/` は `((ac+bd) + (bc-ad)i) / (c²+d²)` を正確に計算し、分母が 1 の部分は Integer にする（`f_divide` の
  `rb_rational_canonicalize`）
- Complex の `==` は、Complex なら部分ごと、実数なら実部と比べて虚部が 0。`<=>` は虚部が 0 どうしのときだけ実部を比べる

## 入れなかったもの（意味論の対象外）

- `Rational(1.5)`・`Rational("1/3")` など Float・String の引数、Float を部分にする Complex（表示の規則が多い）
- Float の `to_r`・`rationalize`（Float の並行スレッドとぶつからないように）、`rationalize(eps)` の引数
- Complex の `abs`・`arg`・`polar`・`fdiv`（Float を返す。`Math.hypot` などが意味論にない）、負の指数や Rational・Complex の指数の `**`
- `rationalize` の呼び出し（意味論の表にはあるが、`harness/ast.rb` が読まない。CRuby の `Float#rationalize(String)` が引数の `abs` を
  問い合わせるので、読む名前に足すとトップレベルに `def abs` を書けなくなる。tables-check）
- Rational・Complex を Hash のキーにする（`hashKeyLike` の外）、`hash`、`step`、`round(half:)`
- 数でない相手との算術（CRuby は `coerce` で TypeError）。`Rational(1, 3) < "a"` は Comparable と同じ ArgumentError

## Spinel との差

Rational は Spinel も CRuby と同じ値を返した（tests/programs/rational_basic.rb・rational_div.rb）。Spinel の docs/limitations.md
（「Rational precision and Complex components」）に書かれた仕様差が2つある:
- Rational は int64 の分子・分母の組で、あふれると RangeError（CRuby は Bignum）。Complex の部分は double と型の印で、
  Rational の部分は Float になる（`Complex(1, 2) / Complex(1, 1)` が `(1.5+0.5i)`。CRuby は `((3/2)+(1/2)*i)`）
- そこで Spinel モードでは、Rational を部分にする Complex と、Rational の分子・分母が 2^31 以上（演算の途中で int64 をあふれうる）、
  Complex の部分が 2^26 以上（double で正確に掛けて足せない）の値を意味論の対象外にする（Integer の内部のメソッド
  `%spinel_small`・`%spinel_pow_small`。CRuby モードでは何もしない）
- `Rational(1, 3) < "a"` を Spinel はコンパイルで断る（spinelean の Ruby の外）

## 表が長くなったことの影響

表を引く証明（`rfl`・`decide +kernel`）が重くなった。`Specs/EnumStopIter.lean` の `pair_diffs` に `maxHeartbeats 1600000`、
`lean/lakefile.toml` の SpinelSemSpecs に `maxHeartbeats = 400000` を足した。表がさらに伸びるなら、名前の前のクラスで表を分けて引く
（`methodKey` のクラスごとの表）ほうがよい。
