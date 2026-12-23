# 入れ子のモジュールの書き換えの、定数の行き先の修正（2026-12-23）

docs/decisions/2026-12-23-constant-lookup.md

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

`harness/source_rewrite_namespaces.rb`・`harness/source_rewrite_modules.rb` が、CRuby と違う定数を指す書き換えをしていた形を直した
（書いた順に祖先を決めるか、書き換えない）。`harness/namespace_check.rb` が、ランダムなプログラムの書き換えの前後を CRuby で比べる。
