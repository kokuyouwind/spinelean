# 後から開くクラスと、クラスの中で隠した名前を、取り違えないようにする（2026-12-31）

決定の記録は [docs/decisions/2026-12-31-names-defined-later.md](../../decisions/2026-12-31-names-defined-later.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

読む側（`harness/`）で、main で違う値になっていた形を直した。関数の名前を分けたもののほかは、読まないようにした。

- `source_rewrite_namespaces.rb`・`source_rewrite_class_variables.rb`: メソッドの中の名前を、後で定義する内側のクラスと決めるのは、外側に同じ名前がないときだけ
- `ast.rb`: クラスやモジュールの本体の定数が、クラスと同じ名前で、本体の中の `M.new`・`M.f`・`rescue M`・`M::K`・`class X < M` に使われていれば読まない
- `source_rewrite_method_table.rb`: `undef` したメソッドと同じ名前の def がトップレベルにあれば、`undef` を読まない
- `source_rewrite_last_match.rb`: `xs.index(v)` と `xs[i]` の代わりに足す関数の名前を分けた
- `source_rewrite_packed_procs.rb`: 開いた組み込みのクラスの def と同じ名前の呼び出しは、組み込みのメソッドに届くとは決めない

確かめているのは `harness/namespace_check.rb`・`harness/rewrite_mix_check.rb`・`harness/rewrite_found.rb`。
