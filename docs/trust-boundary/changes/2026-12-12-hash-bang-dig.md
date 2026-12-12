# Hash の select! などと Integer#[] の Range

docs/decisions/2026-12-12-hash-bang-dig.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`hashKeepBlk_congr`**・**`hashKeepBlk_eventually`** | Hash の `select!` などの1回分（`hashKeepBlk`）は、ブロックが fuel 切れでなければ fuel によらない（DenoteProof.lean） |
| **`hashKeepBangO_congr`**・**`hashKeepBangO_eventually`** | Hash の `select!` などの繰り返し（`hashKeepBangO`）も同じ |
| **`hashBangSendO_congr`**・**`hashBangSendO_eventually`** | `stepMoreO` の残りの場合（`hashBangSendO`）も同じ。`stepMoreO_congr`・`stepMoreO_eventually` がこれを使う |
| **Specs/HashKeepBang.lean** | tests/programs/hash_keep_bang.rb の全体の出力 |

## 主張の変更

凍結した定理の主張は変えていない。既存の補題の主張も変えていない（`stepMoreO_congr`・`stepMoreO_eventually` の証明に場合を1つ足した）。

## 意味論の範囲

Hash の `select!`・`filter!`・`keep_if`・`reject!`・`delete_if`（`hashKeepBangO`。`blockSendO` の残りの場合の `stepMoreO` の、さらに残りの
`hashBangSendO`）と、Integer#[] の2引数・Range（`intAref2`・`intArefRange`・`intArefE`。`intSendMore`）。
テストプログラム tests/programs/hash_keep_bang.rb（定理の対象）と、ランダムな差分テスト harness/hash_bang_check.rb
（make check の hash-bang-check）。

## 信頼する基盤

変えていない（`harness/ast.rb` はもとから `select!` などと `[]` を読む）。
