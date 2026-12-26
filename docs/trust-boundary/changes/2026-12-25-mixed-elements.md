# 種類の混ざった要素の比較と、Regexp・Range を含む値の eql?（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-mixed-elements.md](../../decisions/2026-12-25-mixed-elements.md)。

## 補題と定理

仕様（`lean/SpinelSem/Specs/PeakTemperature.lean`）:

- `PeakTemperature.peak_numbers`: 整数2つの `peak` は、大きいほうを返す
- `PeakTemperature.peak_text`: 片方が整数でもう片方が文字列なら、どの値でも `"unknown"` を返す
- `PeakTemperature.program_output`: テストプログラムの全体の出力

## 主張の変更

なし。

## 意味論の範囲

- 種類の混ざった配列の `max`・`min`、要素2つまでの `sort`・`sort!`、同順のない数の配列の `max(n)`・`min(n)`
- Regexp・MatchData の Hash のキー、オブジェクトや Range を含む `Array#eql?`・`Hash#eql?`
- `Hash#sum`・ブロックつきの `Hash#max`・`min`・`Hash#flatten(n)`・`Comparable#clamp(range)`・`Array#transpose` の例外
- 数でない組み込みの値との `Float#<=>`、組み込みの値との `Range#<=>`
- 文字列の Range の `*r`・`Array(r)`、文字列リテラルの `h.default = "x"`、クラスの値の `Array.new(n, v)`・`Hash.new(v)`・`String.new(s)`

## 信頼する基盤

`harness/ast.rb` が、`rescue` のあるファイルの `[a, b].max`・`min` を `%lit_max`・`%lit_min` と読む。前は、自作の `<=>` があるファイルだけだった。`h.default = "x"` は
内部の `%default_lit=` と読む（`default=` を定義したクラスのないファイルだけ）。
