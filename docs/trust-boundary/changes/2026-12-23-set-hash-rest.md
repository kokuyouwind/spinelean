# Set と Hash の残り: `compare_by_identity`、Hash をキーにする Hash、Set の `freeze`

docs/decisions/2026-12-23-set-hash-rest.md

## 補題と定理

- `lean/SpinelSem/HashKeyLemmas.lean`: Hash をキーにした表を、キーから値への対応として読む `KeyMemo`。`h[k]` は対応の値
  （`hashSendO_get_hash`）、`h.store(k, v)` は対応の更新 `memoSet`（`hashSendO_store_hash`）。`memoSet` は、入れたキーには入れた値を、
  ほかのキーには前の値を返す（`lookup_memoSet`・`lookup_memoSet_ne`）
- `lean/SpinelSem/Specs/HashKeyMemo.lean`: 座標の Hash `{x: x, y: y}` をキーにした覚え書き `remember` の仕様（`remember_call`）。
  `{x: x, y: y}` で入れた値が、別に作った、組の順も違う `{y: y, x: x}` で引ける。全体の出力は `program_output`
- `FrozenLemmas` の `hashSendO_frozen_keeps`・`hashSendO_frozen_mut` は、`hashSendO` が `idHashGetF` を先に見るようになったので証明だけ
  直した（`idHashGetF_frozen`）。`HeapObj.same`（ソートのブロックが何も変えないかの検査）に `idHash` を足した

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
