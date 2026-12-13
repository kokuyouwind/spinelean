# Proc の合成・curry と、call の別名・lambda?・arity・parameters

docs/decisions/2026-12-13-proc-compose-curry.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`procBodyO_congr`**・**`procBodyO_eventually`**・**`procSendO_congr`**・**`procSendO_eventually`** | 合成・curry の Proc の本体と Proc のメソッドについての、評価器と翻訳の一致の部品（DenoteProof.lean） |
| **`dispatch_proc_alias`** | Proc の `[]`・`===`・`yield` は `call` と同じく `procCallName` を呼ぶ（ProcLemmas.lean） |

## 主張の変更

変えていない。

## 意味論の範囲

Proc のメソッドに `[]`・`===`・`yield`・`to_proc`・`eql?`・`lambda?`・`arity`・`parameters`・`<<`・`>>`・`curry` を足した（`procSendO`）。
ヒープに合成と curry の Proc（`HeapObj.procComp`・`HeapObj.procCurry`）を足した。合成の引数が Proc でないとき、
合成・curry の Proc の `curry(n)` は意味論の対象外。テストプログラム `tests/programs/proc_compose_curry.rb`。

## 信頼する基盤

`harness/ast.rb` の `SENDS` に `arity`・`lambda?`・`parameters`・`curry`・`to_proc`・`yield` を足した（レシーバつきの呼び出しとして読む）。
