# Float の配列を返すメソッドと Integer の rect・polar（2026-12-13）

docs/decisions/2026-12-13-float-more.md で残した、結果が配列になる Float のメソッド（`divmod`・`coerce`・`rect`・`rectangular`・`polar`）と、
まだなかった Integer の `rect`・`rectangular`・`polar` を足す。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 足し方

Integer の配列を返すメソッド（docs/decisions/2026-12-13-int-arrays.md）と同じく、本体を意味論の式で書いた `floatArrMethods` を
組み込みのメソッドの表（`builtinEnumTable`）に置く。名前は `builtinMethodNames` に入れないので、`class Float` で同じ名前を定義すれば
そちらが呼ばれる（CRuby と同じ）。`divmod` の商と余りは値の関数 `floatDivmodQE`・`floatDivmodRE` で求め、内部の名前 `%divmod_q`・`%divmod_r`
（Ruby では定義できない）で呼ぶ。
`dispatchO` も評価の規則も変えていない。

## 値（CRuby 4.0.4 の numeric.c・complex.c）

| メソッド | 値 |
| --- | --- |
| `Float#divmod(w)` | `[商, 余り]`（`flo_divmod`）。Integer の w は倍精度にしてから `flodivmod`（`floDivmodQ`。Integer#divmod の Float の商と同じ関数）の商を Integer にする。余りは `flodivmod` の余り。0 の w は ZeroDivisionError（`1.0 % 0` は NaN だが `divmod` は例外）、商が NaN・無限大なら FloatDomainError、数でない w は TypeError「String can't be coerced into Float」 |
| `Float#coerce(w)` | `num_coerce`: Float は `[w, self]`、Integer は `[w.to_f, self]`、nil・true・false は TypeError「can't convert nil into Float」 |
| `rect`・`rectangular` | `[self, 0]`（`numeric_rect`。Integer・Float とも） |
| `polar` | `[abs, arg]`（`numeric_polar`）。Float の `arg` は符号のビットが立っていれば π なので `(-0.0).polar` は `[0.0, π]`、NaN は `[NaN, NaN]` |

- 符号の合わせ方: Spinel の `divmod` は CRuby の `flodivmod` を写した `sp_flo_divmod`（余りに `y * mod < 0` で y を足す）を使い、
  `Float#%` の合わせ方（`mod != 0` で符号が違えば足す。`modNeedsAdjust`）とは違う。`y * mod` が 0 にアンダーフローすると値が変わる
  （`(-3.6535600255383973e-240).divmod(6.800756632621641e-236)` は CRuby も Spinel も `[0, -3.65…e-240]` だが、Spinel の `%` は
  `6.80…e-236`）。そこで Float#divmod の商と余りはモードによらず CRuby の合わせ方にした（ランダムな差分テストで見つけた）。
  Integer#divmod の Float の w（`intDivmodQE`）は Spinel モードで Spinel の `%` の合わせ方のままだが、整数の受け手で値が変わるのは
  商が int64 に収まらない（Spinel モードでは RangeError になる）ときだけなので、結果は変わらない
- 意味論の対象外: String などの `coerce` の引数（CRuby は `Float(w)` で読む。Integer#coerce と同じ扱い）
- Spinel モード: 商が int64 に収まらない `divmod`（`1.0e20.divmod(1)`）と `Integer::MIN.polar`（`abs` があふれる）は RangeError。
  固定版の Spinel も同じく RangeError で止まる

## 足さないもの

- `Float#**`: 結果は C の `pow` の値で、libm の丸めに依存する（正しく丸めた値になるとは限らない）。意味論で写すには、
  正しく丸めた pow を定義して「CRuby と Spinel の libm がその値を返す」ことを差分テストで支えるか、pow を意味論のパラメータにするかを
  決める必要がある。前者は glibc の pow が正しく丸めると文書で保証していない（誤差 1 ulp 未満を目標にしている）ので、
  外れる入力を差分テストが見逃す危険がある。この PR では足さず、Math モジュール（`sqrt` 以外も libm に依存する）と一緒に別に決める
- `to_r`・`rationalize`・`to_c`・`i`: Rational・Complex は意味論にない

## Spinel との差

tests/programs/float_arrays.rb は CRuby・Spinel・意味論で一致する。ランダムな差分テスト（harness/float_arrays_check.rb）で2つ見つけた。
下書きは非公開の Artifact「Spinel バグ報告の下書き」に足した（どちらも束 T12・優先度 C）。差分テストではこの呼び出しを Spinel と比べる
プログラムから外した（tests/programs/float_arrays_spinel_bugs.rb）。

- 有限の受け手の `Float#divmod` で商が無限大にあふれる（`1.0e300.divmod(1.0e-300)`）と、Spinel は FloatDomainError でなく RangeError。
  受け手が無限大のときと商が NaN のときは FloatDomainError で CRuby と同じ（reports/2026-12-13-float-divmod-inf-range-error.md）
- 型が Float と分かっている NaN・無限大の受け手を 0 で `divmod` すると（`(0.0 / 0).divmod(0.0)`）、Spinel は ZeroDivisionError でなく
  FloatDomainError（受け手の NaN・無限大を 0 の除数より先に調べる。reports/2026-12-13-float-divmod-zero-check-order.md）

ほかに試した範囲（0.0・-0.0・無限大・NaN・非正規化数・最大の値・ランダムなビット列の倍精度と int64 の端）では、上の符号の合わせ方を
CRuby のものにしたあと、Spinel は CRuby と同じ値と例外を返した。

凍結した定理の主張は変えていない。
