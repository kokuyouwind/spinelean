# String#unpack・unpack1 と Symbol#encoding

docs/decisions/2026-12-15-string-unpack.md

## 補題と定理

lean/SpinelSem/UnpackLemmas.lean に足した。

| 定理 | 内容 |
| --- | --- |
| **`unpackInt_one`**・**`unpackInt_neg_one`** | 1バイトの符号なしの整数はそのバイト、`0xff` の符号つきは -1 |
| **`unpackRun_hello_C_star`** ほか | `"hello"` の `C*`・`l`・`C9`（末尾の nil）・`a2A*`、`Cx9`（値の後の例外）、base64 の `m` の例 |

SpecSupport の `strArrNames` の場合分けに `unpack` の場合を足した（主張は同じ）。

## 主張の変更

変えていない。凍結した定理（Correct.lean）と既存の補題の主張は同じ。

## 意味論の範囲

`String#unpack`・`unpack1`・ブロックつきの `unpack`（lean/SpinelSem/UnpackOps.lean の `unpackRun`。CRuby 4.0.4 の pack.c の
`pack_unpack_internal` を写した。浮動小数点数・ポインタの書式、ASCII でないバイトの String と 2**63 以上の整数を取り出すものは対象外）、
`Symbol#encoding` と Encoding のオブジェクト（`encodingVal`・`encSend`）を足した。テストプログラム `tests/programs/string_unpack.rb`・
`string_unpack_spinel_bugs.rb`、差分テスト harness/unpack_check.rb（`make check` の `unpack-check`）。

## 信頼する基盤

`harness/ast.rb` が `unpack`・`unpack1`・`encoding`・`ascii_compatible?`・`dummy?` をレシーバつきの呼び出しとして読み、
ブロックつきの `unpack` を読むようにした。
