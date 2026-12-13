# Float の配列を返すメソッドと Integer の rect・polar

docs/decisions/2026-12-13-float-arrays.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `evalSend_float_divmod_q_float`・`evalSend_float_divmod_q_int` | `Float#divmod` の商は CRuby の `flodivmod` の商（`floDivmodQ true`）を Integer にしたもの。Integer の w は倍精度にしてから同じ（`Specs/FloatArrays.lean`） |
| `evalSend_float_divmod_r_float` | `Float#divmod` の余りはモードによらず CRuby の `Float#%`（`floatMod true`）の値 |
| `evalSend_float_divmod_q_zero` | 0 の w の `divmod` は ZeroDivisionError |
| `Specs/FloatArrays.lean` | tests/programs/float_arrays.rb 全体の出力 |

## 主張の変更

変えていない。

## 意味論の範囲

Float の `divmod`・`coerce`・`rect`・`rectangular`・`polar` と Integer の `rect`・`rectangular`・`polar`（本体を意味論の式で書いた
`floatArrMethods` を `builtinEnumTable` に置く。`divmod` の商と余りは内部の `%divmod_q`・`%divmod_r`）。数・nil・true・false でない
`coerce` の引数は意味論の対象外。`divmod` の余りの符号の合わせ方はモードによらず CRuby のもの（Spinel の `divmod` も同じ）。`Float#**` は libm の `pow` の丸めの写し方を決めていないので足していない。
テストプログラム tests/programs/float_arrays.rb、tests/programs/float_arrays_spinel_bugs.rb、ランダムな差分テスト harness/float_arrays_check.rb
（make check の float-arrays-check）。

## 信頼する基盤

`harness/ast.rb` の `SENDS` に `rect`・`rectangular`・`polar` を足した（`divmod`・`coerce` はもとからある）。
