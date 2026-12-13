# 組み込みの例外クラスの new と、例外のオブジェクトのメソッド

docs/decisions/2026-12-13-exception-methods.md

## 補題と定理

足していない（意味論の定義だけ。既存の証明は変えずに通る）。

## 主張の変更

変えていない。

## 意味論の範囲

組み込みの例外クラスの `C.new`・`C.new(m)`（内部のメソッド `%exc_new`）と、例外のオブジェクトの `inspect`・`detailed_message`・
`exception`・`exception(m)`・`==`（決まる場合だけ）を足した。`p` と Hash・配列の中の例外のオブジェクトの `inspect` も。
`backtrace`・`cause`、同じクラスとメッセージの `==`、error_highlight・did_you_mean が行を足しうるクラスの `detailed_message` は
意味論の対象外。テストプログラム `tests/programs/exception_methods.rb`。

## 信頼する基盤

`harness/ast.rb` が、組み込みの例外クラスの `C.new(m)` を `nil.%exc_new("C", m)` に読むようにした。
