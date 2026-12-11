# String と Symbol の問い合わせと新しい String を返すメソッド

docs/decisions/2026-12-11-string-queries.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`evalSend_str_strip` ほか** | `strip`・`start_with?`・`end_with?`・`ljust`・`rjust`・`capitalize` と Symbol の `name` を `evalSend` に当てた形（StrQueryLemmas.lean） |
| **`strip_lstrip`・`strip_rstrip`・`strip_strip`・`strip_head`・`strip_last`** | `strip` の結果は先頭と末尾に空白・NUL を持たず、もう一度 `strip` しても変わらない |
| **`rjust_length`・`rjust_suffix`・`rjust_pad_mem`** | `rjust` の結果の長さは幅か元の長さ、元の文字列で終わり、前に足した部分は詰め物の文字だけ |
| **`isAscii_strip`** | `strip` の結果も ASCII |
| **Specs/StringQueries.lean** | `clean_call`（前後の空白・NUL を取った行、`#` で始まれば nil）・`clean_trimmed`（返す文字列は先頭も最後も空白・NUL でなく `#` で始まらない）・`pad_num_call`・`pad_num_shape`（0 で右寄せした長さ、元の文字列で終わり、前は `0` だけ）・`label_call`（Symbol の名前の `capitalize`）と全体の出力 |

`freshO_str_fresh`（FreshResultLemmas.lean）の証明を、`strFreshNames` が長くなった分だけ場合を増やして直した（主張は同じ）。

## 主張の変更

変えていない。

## 意味論の範囲

String と Symbol の上のメソッド（`strSendMore`・`symSendMore`。文字の並びの関数は StrQueryOps.lean）。ASCII でない文字列と String でない引数
（一部を除く）は意味論の対象外。テストプログラム tests/programs/string_queries.rb（定理の対象）・string_queries_all.rb と、
ランダムな差分テスト harness/str_query_check.rb（make check の str-query-check）。

## 信頼する基盤

`harness/ast.rb` の `SENDS` と `OPEN_CLASSES` の String に上のメソッドの名前を、`harness/fresh_strings.rb` の `FRESH_CALLS` に新しい String を返すものを足した。
