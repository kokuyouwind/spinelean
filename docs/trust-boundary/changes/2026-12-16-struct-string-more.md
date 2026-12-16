# Struct の to_h のブロックと dig の TypeError、String の to_r・ブロックつき match・Enumerator、nil の to_r、MatchData・Regexp の残り

docs/decisions/2026-12-16-struct-string-more.md

## 補題と定理

- `lean/SpinelSem/DenoteProof.lean`: `strMatchBlkO_congr`・`strMatchBlkO_eventually` を足し、`strValBlockO`・`strBlockO` の congr・eventually の
  場合分けに入れた。`strRefSendO` の場合分けの条件を `strRefEnumrNames` に合わせた（主張は同じ）
- `lean/SpinelSem/ObjectIntrospectLemmas.lean`: 4つの補題の証明に `%dig` の分岐を開く `simp` の項を足した（主張は同じ）

## 主張の変更

凍結した定理の主張・既存の補題の主張は変えていない。

## 意味論の範囲

- Struct: ブロックつきの `to_h`（`structToH`。組の検査は `hashToHBlkM` と共有する `setPairE`）。`dig` の途中の値が Array・Hash・Struct・nil 以外なら、
  Symbol・true・false・Range・Proc は TypeError、ほかは内部のメソッド `%dig`（`digOn`）で `objIntrospect` がクラスの `dig` を呼ぶか TypeError
- NilClass: `to_r`・`rationalize`・`to_c`
- String: `to_r`（`lean/SpinelSem/StrToROps.lean` の `strToRat`。rational.c の `parse_rat` を写した。指数が 10000 を越えるもの、Spinel モードで
  分子・分母が 2^31 以上のものは対象外）。ブロックつきの `match`（`strMatchBlkO`）。書き換えできる String のブロックなしの `upto`・`each_char` は
  受け手の参照を覚えた Enumerator（`strRefEnumrNames`。2つの引数の `upto` は前と同じく対象外）
- MatchData: `bytebegin`・`byteend`。Regexp: `encoding`（ASCII だけの中身で US-ASCII）

テストプログラム tests/programs/struct_to_h_block.rb・struct_to_h_block_errors.rb・struct_dig_no_dig_spinel_bugs.rb・nil_to_r.rb・string_to_r.rb・
string_enum_mutable.rb・string_upto_mutable_spinel_bugs.rb・string_match_block.rb・string_match_block_spinel_bugs.rb。

## 信頼する基盤

`harness/ast.rb`: `bytebegin`・`byteend` をレシーバつきの呼び出しに、`to_r` を String の組み込みのメソッドの名前に足した。
