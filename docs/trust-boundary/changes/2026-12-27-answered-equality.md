# 変換の名前に答えるクラスの `==`（2026-12-27）

決定の記録は [docs/decisions/2026-12-27-answered-equality.md](../../decisions/2026-12-27-answered-equality.md)。

## 補題と定理

なし。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。`==` か `<=>` を定義し、`respond_to?`・`respond_to_missing?` で `to_ary`・`to_str`・`to_hash` に答えうるファイルは、
読まなくなった（前は、組み込みの値の `==` が違う値になることがあった）。

## 信頼する基盤

`RespondPass`・`MissingPass`・`OperatorPass` が書き換えるかの判定（`Answers#handed_equality?`）が加わる。読む範囲は狭くなる。
確かめているのは `harness/implicit_method_check.rb --kind answer`。
