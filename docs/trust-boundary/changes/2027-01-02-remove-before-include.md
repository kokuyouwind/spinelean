# 後で混ぜるモジュールにだけ同じ名前があるときの remove_method（2027-01-02）

決定の記録は [docs/decisions/2027-01-02-remove-before-include.md](../../decisions/2027-01-02-remove-before-include.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

読む側の `source_rewrite_method_table.rb` は、`remove_method` を `super` を呼ぶ def に書き換えるとき、その所で `super` が届くことを確かめる。届かなければ読まない。
確かめているのは `harness/method_table_check.rb` と `harness/rewrite_found.rb`。
