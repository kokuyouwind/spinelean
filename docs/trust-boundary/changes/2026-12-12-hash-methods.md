# Hash のブロックなしのメソッドの続きと nil・true・false の演算

docs/decisions/2026-12-12-hash-methods.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`evalBinOp_eq_mode`・`eqH_mode`・`hashValEq_eq`** | `==` の比べ方は Integer の範囲のモードによらない（`hashSendMore` が CRuby モードの `eqH` で比べてよい理由。HashMoreLemmas.lean） |
| **`hashLookup_append`・`hashLookup_hashInsert`・`hashLookup_foldl_insert`・`hashLookup_reverse`** | 組の列をつないだもの・組を足したもの・順に足したものを探す |
| **`hashLookup_merge`** | `merge` の結果を探すと、引数の Hash にあればその値、なければ元の Hash の値 |
| **`hashSendO_merge`・`hashSendO_values_at`・`hashSendO_key`** | Hash へのそれぞれの呼び出し |
| **Specs/HashSettings.lean** | tests/programs/hash_settings.rb の全体の出力 |

`hashSendO_ref_key`（FreshStringLemmas.lean）の証明を、`hashSendCore` の最後の場合が `hashSendMore` に渡すようになった分だけ直した（主張は同じ）。

## 主張の変更

変えていない。

## 意味論の範囲

Hash のブロックなしのメソッドの続き（`hashSendMore`）と、Array・Hash のキーで探す呼び出し（`hashMissO`）、nil・true・false の `&`・`|`・`^`・`===` と
nil の `to_i`・`to_f`（`nilSendMore`・`boolSendMore`）。テストプログラム tests/programs/hash_settings.rb（定理の対象）と、
ランダムな差分テスト harness/hash_more_check.rb（make check の hash-more-check）。

## 信頼する基盤

`harness/ast.rb` の `SENDS` に Hash の新しいメソッドの名前を足した。
