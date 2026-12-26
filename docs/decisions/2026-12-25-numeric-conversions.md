# `Rational(x)`・`Complex(x)` に、数でない値やいろいろな文字列を渡す（2026-12-25）

[2026-12-24-heap-objects.md](2026-12-24-heap-objects.md) と [2026-12-24-builtin-keywords.md](2026-12-24-builtin-keywords.md) の続き。
`Rational(x)` を補う書き換え（`FillPass`）と、`Rational(x, exception: false)` の書き換え（`BuiltinKeywordPass`）は、別々の定義を置いていて、
どちらも一部の値だけを決めていた。CRuby 4.0.4 の `nurat_convert`・`nucomp_convert` の順に書き直し、1つの表にまとめた
（`harness/source_rewrite_number_convert.rb`）。

## 1. 決めたこと

| 形 | 結果 |
| --- | --- |
| `Rational(:a)`・`Rational(1..2)`・`Rational(Object.new)` | TypeError `can't convert Symbol into Rational`（クラスの名前は引数のもので、`Range`・`Object` になる） |
| `Rational(:a, 1)`・`Rational(1, [1])` | TypeError `not an integer`。`exception: false` なら nil |
| `Rational(Float::INFINITY, :a)` | FloatDomainError。引数は左から変換し、`exception: false` でも起きる |
| `Rational("1/2.5")`・`Rational("-3e-2/4")` | 文字列の全体が数なら読む |
| `Rational("1/0")` | ZeroDivisionError。`exception: false` なら nil |
| `Complex(:a, 1)`・`Complex(1, :a)` | TypeError `not a real` |
| `Complex(:a, 1, exception: false)` | TypeError `not a real`（2つ目が数のときは、`exception: false` でも起きる） |
| `Complex(1, :a, exception: false)` | nil |
| `Complex("2i")`・`Complex("1/2+3i")` | 全体が数なら読む |

## 2. 決めないもの

対象外で止める。

- `Rational("1.")`・`Rational("5e ")`・`Rational("1_/2")`: 数の後ろに余分な文字があっても CRuby が受け取ることのある書き方
- `Complex("1/0x")`・`Complex("0/2i")`・`Complex("1@2")`
- 虚部が 0 でない Complex を渡す形、`to_c` を持つオブジェクト、ASCII でない文字列

文面に `to_r`・`to_int`・`to_c` の定義も `Time`・`Numeric` もなければ、組み込みの値のほかにこれらを持つ値はないので、定義の中の
`respond_to?` を false にして置く。`respond_to?` があると止まる、ほかの書き換えに響かせないため。

## 3. 確かめ方

- `harness/number_convert_check.rb`（`make check` の `number-convert-check`）: 置く定義を CRuby で動かし、CRuby の `Rational()`・`Complex()` と、
  値と例外を比べる。乱数の文字列と、38 種類の値のすべての組で、違うものは 0
- `tests/programs/rational_complex_arguments.rb`・`share_ratio.rb`
- `Rational(`・`Complex(` を含む Spinel のテスト 386 本: 一致 +6、一致しなくなったもの 0。
  2026-12-25-missing-methods.md の意味論（`respond_to?` の範囲を広げたもの）と一緒なら、さらに増える

前の定義には、`Rational("5e ")` を ArgumentError にする（CRuby は 5）などの誤りがあった。いまは決めない。
