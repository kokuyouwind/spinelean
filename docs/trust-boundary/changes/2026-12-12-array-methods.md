# 配列のブロックなしのメソッドの続き

docs/decisions/2026-12-12-array-methods.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`eqlMem_eqlUniq`・`eqlUniq_nodup`・`eqlUniq_of_nodup`・`eqlUniq_append_mem`** | `eql?` で重なりを除いた列（`uniq`・`\|`・`union`）の要素は元の列のもので、重ならない（ArrayMoreLemmas.lean） |
| **`prodRows_length`** | `product` の組の数は長さの積 |
| **`arraySendO_slice2`・`arraySendO_or`・`binopO_arr_times`** | 配列へのそれぞれの呼び出し |
| **Specs/ArrayPages.lean** | tests/programs/array_pages.rb の全体の出力と、`page`・`merge_lists`・`ruler` の仕様 |

## 主張の変更

凍結した定理の主張は変えていない。補題 `binop_r_int`・`binop_r_str`（RubyMLemmas.lean）に前提 `[NoArrMul op a]` を、
`binop_ref_nonref` に前提 `(hm : cls = "Array" → op ≠ .mul := by simp)` を足した（配列の `*` が `evalBinOp` でなくなったため。
弱める変更だが、凍結した主要定理ではない補題で、`*` 以外の演算子と配列でない左辺ではインスタンスで前提が埋まるので、使う側は変えていない）。

## 意味論の範囲

配列のブロックなしのメソッドの続き（`arraySendRest`）と、配列の `+`・`*`（`arrPlusO`・`arrTimesO`・`arrTimesStrO`）。
テストプログラム tests/programs/array_pages.rb（定理の対象）と、ランダムな差分テスト harness/array_more_check.rb（make check の array-more-check）。

## 信頼する基盤

`harness/ast.rb` の `SENDS` に配列の新しいメソッドの名前を足した。
