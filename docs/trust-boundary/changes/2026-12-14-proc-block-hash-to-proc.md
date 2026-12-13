# Proc の call に渡すブロックと Hash#to_proc

docs/decisions/2026-12-14-proc-block-hash-to-proc.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`blockDispatchO_proc_call`** | Proc の `call`・`[]`・`===`・`yield` にブロックを渡しても、ブロックなしの呼び出しと同じ（ProcLemmas.lean） |
| **`dispatch_hash_to_proc`** | `h.to_proc` は `hashProcObj`（`lambda { \|%k\| %h[%k] }`）を新しい番地に置く（ProcLemmas.lean） |

## 主張の変更

変えていない。

## 意味論の範囲

`blockDispatchO` で、Proc の `call` と別名へのブロックを使わずに Proc を呼ぶようにした（`userBlockTarget` は `none`）。
Hash のメソッドに `to_proc` を足した（`hashSendCore`・`hashProcObj`）。Proc の `parameters` は `%` で始まる引数の名前を出さない（`procParamRow`）。
テストプログラム `tests/programs/proc_block_hash_to_proc.rb`。

## 信頼する基盤

`harness/ast.rb` が `call`・`[]`・`===`・`yield` を引数つきのブロックつきの呼び出しとして読む（`PROC_CALL_SENDS`）。
