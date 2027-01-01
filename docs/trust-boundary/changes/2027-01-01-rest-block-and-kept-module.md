# 外の変数を書き換える `*x` のブロックと、定数に入れたモジュールの new（2027-01-01）

決定の記録は [docs/decisions/2027-01-01-rest-block-and-kept-module.md](../../decisions/2027-01-01-rest-block-and-kept-module.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

読む側（`harness/`）で、main で違う値になっていた形を直した。

- `source_rewrite_many_procs.rb`・`source_rewrite_procs.rb`: `*x` だけを受け取るリテラルの `x` を本体の変数にするとき、外に同じ名前の変数があれば名前を変える
- `source_rewrite_module_values.rb`: 値を代入した定数への `new` は、中身がモジュールなら対象外で止まる

確かめているのは `harness/proc_check.rb`・`harness/module_value_check.rb`・`harness/rewrite_found.rb`。
