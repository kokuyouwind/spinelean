# 後から開くクラスと、クラスの中で隠した名前を、取り違えないようにする（2026-12-31）

決定の記録は [docs/decisions/2026-12-31-names-defined-later.md](../../decisions/2026-12-31-names-defined-later.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

読む側（`harness/`）で、main で違う値になっていた形を、読まないようにした。

- `source_rewrite_namespaces.rb`・`source_rewrite_class_variables.rb`: メソッドの中の名前を、後で定義する内側のクラスと決めるのは、外側に同じ名前がないときだけ
- `ast.rb`: クラスやモジュールの本体の定数が、クラスと同じ名前なら読まない

確かめているのは `harness/namespace_check.rb`・`harness/rewrite_found.rb`。
