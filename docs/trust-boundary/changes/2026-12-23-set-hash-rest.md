# Set と Hash の残り: `compare_by_identity`、Hash をキーにする Hash、Set の `freeze`

docs/decisions/2026-12-23-set-hash-rest.md

## 主張の変更

凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

新しく意味論の中に入ったもの:

- `Set#compare_by_identity`・`Set#dup` と、Set の `freeze`・`frozen?`。ヒープの中身に構成子 `HeapObj.idHash`（同一性で比べる Set の要素の表）を
  足した
- Hash を中身で比べるキーにすること（Hash のキー、Set の要素、`uniq`・`tally`・`group_by`・`-`・`&`・`|`）
- Hash リテラルのキーに、Set・ヒープに置いたオブジェクト・書き換えできる String を書くこと

直した誤り: 重なる要素のある Array を渡した `Set#^`（`Set[1] ^ [1, 1]` が `Set[1]` になっていた。CRuby は `Set[]`）。

対象外のまま: 決定の記録の「入れなかったもの」。

テストプログラムは tests/programs/set_by_identity.rb・set_freeze.rb・hash_key_hash.rb・hash_key_memo.rb と、Spinel との差の set_spinel_bugs.rb。
ランダムな差分テストは `harness/set_hash_check.rb`（`make check` の `set-hash-check`）。

## 信頼する基盤

`harness/ast.rb` は、`compare_by_identity` を書いたプログラムで、計算した文字列をいつも番地を持つ String にし（`harness/fresh_strings.rb`）、
クラスに見えない書き込みメソッド `%frozen` を足してオブジェクトをヒープに置く。どちらも前からある読み替えで、使う条件を広げた。
