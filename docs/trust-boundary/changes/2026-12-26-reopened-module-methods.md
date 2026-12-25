# 書き換えが組み込みのメソッドを「ない」とみなす誤りを直す

関係する決定: docs/decisions/2026-12-25-bare-calls.md・2026-12-25-constant-blocks.md

main の全体チェック（種 122604 の `source_rewrite_check.rb`）が見つけた、書き換えた後だけ NoMethodError になる2つの形を直した。

## 主張の変更

変えていない。Lean のファイルは触っていない。

## 信頼する基盤

- `harness/source_rewrite_lacks_bare.rb`: ファイルが `module Enumerable` などを開き直していても、もとのメソッドを持つとみなす。
  前は、開き直しに書いてある名前だけを見ていたので、`include Enumerable` したクラスの中の `min_by { … }` を NoMethodError に書き換えていた
- `harness/source_rewrite_constant_blocks.rb`: `BasicObject` を継承するクラス（間に別のクラスがあるときと、開き直した本体も）の中の `::Kernel.proc { … }` は書き換えない。
  受け手を消した `proc { … }` は、そのクラスでは Kernel に届かない。この形は読めないものに戻る
- 確かめ方: `tests/programs/enumerable_reopen_bare_call.rb` と、`harness/rewrite_mix_check.rb` の `FIXED` の5本
