# 書き換えが重なるプログラムの差分テストで見つけた誤りの2回目（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-rewrite-mix-more.md](../../decisions/2026-12-24-rewrite-mix-more.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

変更なし（`Eval.lean` は同じ）。

## 信頼する基盤

基盤に加わるものはない。読む前の書き換えと、クラスの本体の読み方の誤りを4つ直した。

- `harness/ast_class_body.rb`: 開き直したクラスの本体の、`self` でないものへの `def` を断る
- `harness/source_rewrite.rb`: クラスとモジュールに同じ名前を使うファイルは、どの段も書き換えない
- `harness/source_rewrite.rb`: 名前にできないバイト列の文字列で止まった段は、何も書き換えない
- `harness/source_rewrite_reflection.rb`: 正しくない UTF-8 の文字列は、インスタンス変数の名前とみなさない
- `harness/source_rewrite_core.rb`: 開いたクラスのメソッドとの呼び分けで、クラスが自分のメソッドを持つのは、はじめに定義した文から

確かめているのは `harness/rewrite_mix_check.rb`（`make check` の `rewrite-mix-check`）の `FIXED`。
