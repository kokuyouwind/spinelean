# 自分を定義し直すメソッド、Proc の写し、自作の merge がある所の Hash#merge を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-self-redefine.md](../../decisions/2026-12-25-self-redefine.md)。

## 補題と定理

`lean/SpinelSem/Specs/QuadrupleCopy.lean` に、`tests/programs/quadruple_copy.rb` の仕様を足した。

- `program_output`: 全体の出力
- `copy_proc`: Proc の写しを作る関数は、受け取った Proc を返し、状態を変えない
- `double_call`: `proc { |a| a * 2 }` を整数で呼ぶと、2倍を返す（前提: 結果が整数の範囲に収まる）
- `quadruple_spec`: `quadruple(x)` は `x * 2 * 2` を返す（前提: `x * 2` と結果が整数の範囲に収まる）

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、はじめの呼び出しで自分を `define_singleton_method` で定義し直すクラスの関数、`equal?` もあるファイルの
`Proc#dup`・`Proc#clone`、自作の `merge` もあるファイルの、何行かのブロックを付けた `merge` に広がった。

## 信頼する基盤

Ruby ソースから意味論の AST への変換が広がった。新しいファイルは `harness/source_rewrite_self_redefine.rb` と `harness/source_rewrite_proc_same.rb`。
ここに誤りがあると、元と違うプログラムについての証明になる。信頼するのは次の判定。

- 定義し直したことを、書き換えた関数のほかから見る書き方が、ファイルにないこと（`SelfRedefinePass::SEEN`・`mentions`）
- 2つの Proc を作った所が違えば、違うオブジェクトであること（`ProcSamePass#origin`）。作った所が同じなら、代入が1度しか動かないこと（`straight?`）

確かめているのは `harness/self_redefine_check.rb` と `harness/source_rewrite_check.rb`。

くり返しの中に書いたクラスの関数は、動くたびに元のメソッドに戻るので、書き換えない（`SelfRedefinePass#once?`）。ブロックだけの変数
（`|; a|`）に隠れる名前は、外の代入をたどらない（`ProcSamePass#only_write`）。
