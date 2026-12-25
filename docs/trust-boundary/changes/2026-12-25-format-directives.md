# 意味論の `format` が持たない書式と値を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-format-directives.md](../../decisions/2026-12-25-format-directives.md)。

## 補題と定理

`lean/SpinelSem/Specs/MeterReport.lean`（`tests/programs/meter_report.rb`）:

- `program_output`: 全体の出力（CRuby モードと Spinel モードで同じ）。足した `format` の関数を、カーネルが計算する
- `reading_spec`: すべての整数 `raw` について、`Meter.new(raw).reading` は `raw` を 0〜4095 に収めた値
- `clamped_range`: その値は 0 以上 16^3 未満

依存する公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。決定の記録の書式と値が、読む前の書き換えで動くようになった。

## 信頼する基盤

- `harness/library_sources/format.rb` が、CRuby の `format` と同じ値と例外を返すこと
- `harness/source_rewrite_format.rb` が、`format` の意味を変える定義のあるファイルを除くこと。呼び出しをまとめる部品は
  `harness/source_rewrite_functions.rb`
- `harness/fresh_strings.rb` は、足した関数の結果を新しい String と見る

検査は `make format-directives-check`。
