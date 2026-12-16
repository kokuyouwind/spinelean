# String の to_c、書き換えできる String のブロックつき sub、ブロックなしの gsub の Enumerator

docs/decisions/2026-12-16-string-to-c-sub-block.md

## 補題と定理

- `lean/SpinelSem/EnumrSizeLemmas.lean`: `enumrSizePats` に `gsub` を足した（`enumrPlainSizeE` の nil の枝。主張は同じ）
- `Eval.lean` の `dispatchO_str` と `RubyMLemmas.lean` の `dispatch_of_noObj`・`dispatch_str` に前提 `(f = "gsub") = False` を足した。
  既定値 `by simp` で埋まるので、既存の呼び出しはそのまま通る（名前がリテラルの呼び出しでは主張は同じ）
- `RubyMLemmas.lean` に `dispatch_str_gsub` を足した（引数が1つでない `gsub` は組み込みのメソッドと同じ）。
  `Specs/StringEdits.lean` の `snake_call` は `gsub("-", "_")` の呼び出しをこれで開く（定理の主張は同じ）
- `DenoteProof.lean` の `strSendO`・`strRefSendO`・`strBlockO`・`dispatchO` の congr・eventually の補題と、`SpecSupport.lean` の
  文ごとの補題を、新しい `gsub`・`sub` の枝に合わせて場合分けを足した（主張は同じ）

## 主張の変更

凍結した定理の主張は変えていない。補題 `dispatchO_str`・`dispatch_of_noObj`・`dispatch_str` には、意味論に足した `gsub` の枝を除くための
前提 `(f = "gsub") = False`（既定値 `by simp`）を足した。可変長引数の `hrest` と同じ形で、名前がリテラルの使い方では既定値で埋まる。

## 意味論の範囲

- String: `to_c`（`lean/SpinelSem/StrToCOps.lean` の `strToComp`。complex.c の `parse_comp` を写した。極形式は対象外。Spinel モードでは
  数字・符号・`i`・空白だけの文字列で、部分が int64 に入るものだけ）。書き換えできる String のブロックつきの `sub` は呼んだときの中身の複製を
  置き換える（`strBlockO`）。書き換えのない String のブロックなしの `gsub(pat)` は Enumerator（`strGsubEnumrM`。`size` は nil）。
  書き換えできる String のブロックなしの `gsub(pat)` は対象外（`strRefSendO`）

テストプログラム tests/programs/string_to_c.rb・string_to_c_spinel_bugs.rb・string_sub_block_mutable.rb・string_gsub_enumerator.rb。

## 信頼する基盤

変えていない。
