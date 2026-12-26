# `Rational(x)`・`Complex(x)` の変換（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-numeric-conversions.md](../../decisions/2026-12-25-numeric-conversions.md)。

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.ShareRatio.program_output` | `tests/programs/share_ratio.rb` 全体の出力（2つのモードで同じ） |
| `rational_same` | `ratio(r)` は、どんな Rational でも r をそのまま返す |
| `sym_zero`・`nil_zero` | `ratio` に Symbol・nil を渡すと、TypeError を `rescue` が受けて 0 |

公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

変えていない。前提も足していない。

## 意味論の範囲

`Eval.lean` は変えていない。

## 信頼する基盤

- `harness/source_rewrite_number_convert.rb`: `Rational()`・`Complex()` の代わりに置く定義。`FillPass` と `BuiltinKeywordPass` の別々の
  定義をやめて、この1つにした。検査は `make check` の `number-convert-check`

自作の `to_r`・`to_int` は1度だけ呼び、`to_r` が Rational を返さなければ TypeError にする（`tests/programs/review_rational_operands.rb`・
`review_rational_to_int.rb`）。

桁が C の int・long に入らない `round(half:)` は RangeError にする（`tests/programs/review_round_digits.rb`）。
