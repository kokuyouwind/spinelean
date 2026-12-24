# 書き換えが重なるプログラムの差分テスト（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-rewrite-mix.md](../../decisions/2026-12-24-rewrite-mix.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

変更なし（`Eval.lean` は同じ）。

## 信頼する基盤

基盤に加わるものはない。読む前の書き換えと `harness/ast.rb` の誤りを9種類直した。

- `MissingPass`: `private` の後ろの `method_missing` から作る `def` を、クラスの本体の先頭に置く
- `UndefPass`: 取り消した名前の、2度目の取り消し・`alias`・`private :f` があるファイルを書き換えない
- 上のクラスが違う開き直しがあるファイルは、どの段も書き換えない
- `CorePass`: 組み込みのクラスを継承し、後で開き直すクラスがあるファイルを書き換えない
- クラスの名前を元に戻す段（`NamespacePass`・`ObjectPass`）: rescue の変数を、メソッドごとに分けて見る
- ブロックを Proc のまま持つメソッドの Enumerator は、回すときに意味論の対象外で止める

確かめているのは `harness/rewrite_mix_check.rb`（`make check` の `rewrite-mix-check`）。CRuby と意味論を直接比べるので、書き換えと読む側の両方の誤りが見つかる。
