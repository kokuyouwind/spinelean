# Integer の問い合わせと割り算の仲間

docs/decisions/2026-12-11-int-queries.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`evalSend_positive` ほか** | `positive?`・`negative?`・`nonzero?`・`integer?`・`finite?`・`infinite?`・`succ`・`pred`・`div`・`modulo`・`remainder`・`ceildiv` を `evalSend` に当てた形（IntQueryLemmas.lean） |

## 主張の変更

変えていない。

## 意味論の範囲

Integer の `positive?`・`negative?`・`nonzero?`・`integer?`・`finite?`・`infinite?`・`succ`・`pred`・`div`・`modulo`・`remainder`・`ceildiv`
（`intSendMore`）。`div`・`remainder`・`ceildiv` の Float の引数は意味論の対象外。テストプログラム tests/programs/int_queries.rb。

## 信頼する基盤

`harness/ast.rb` の `SENDS`・`OPEN_CLASSES` に上の名前を足した（レシーバつきの呼び出しとして読む）。
