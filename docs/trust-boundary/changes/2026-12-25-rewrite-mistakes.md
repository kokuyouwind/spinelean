# 書き換えが静かに違う結果を出していた形を直す（2026-12-25）

docs/decisions/2026-12-25-rewrite-mistakes.md

## 主張の変更

変えていない。

## 意味論の範囲

`lean/` は変えていない。テストプログラムは `format_not_string.rb`・`last_match_default_proc.rb`・`last_match_method_value.rb`。

## 信頼する基盤

- `ValueOpPass`: `format`・`sprintf` の1つ目が String でないとき、組み込みの値は TypeError、ほかは意味論の対象外にする
- `DefaultProcPass`・`MethodPass`: `$~` を読むファイルで、鍵が正規表現かもしれない `s[k]`・`k === s` は、補いの関数に移さず、その場に展開する
  （`sets_last_match?`、`harness/source_rewrite.rb`）
