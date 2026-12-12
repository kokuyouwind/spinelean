# ブロックをとる String のメソッド

docs/decisions/2026-12-12-string-blocks.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`strItemsO_congr`・`strItemsO_eventually`・`strGsubBlkO_congr`・`strGsubBlkO_eventually`・`strValBlockO_congr`・`strValBlockO_eventually`** | 新しい繰り返しも、ブロックと fuel が大きくなっても結果が変わらない（DenoteProof.lean。`hashBangSendO_congr`・`strBlockO_congr` などに足した） |
| **`blockLoop_items`・`strItemsO_run`** | 決まった並びを渡す繰り返しの各回の状態と値（StrBlockLemmas.lean） |
| **`blockSendO_str_each_byte`・`blockSendO_str_each_line`・`blockSendO_str_gsub`・`strBlockItems_each_byte`・`strBlockItems_each_line`** | 書き換えのない String の呼び出しを繰り返しに当てた形 |
| **`interleave_gsubPieces`・`strGsubBlkO_const`** | ブロックが状態を変えずにいつも `r` を返す `gsub(t) { ... }` は `gsub(t, r)` と同じ |
| **Specs/StringBlockSpecs.lean** | `byte_sum_call`（each_byte で文字の番号の和）・`line_count_call`（each_line で行の数）・`bracket_call`（gsub のブロックで囲むのは `gsub(t, "[" + t + "]")` と同じ）と全体の出力 |

## 主張の変更

凍結した定理の主張は変えていない。

## 意味論の範囲

String の `each_byte`・`each_codepoint`・`each_line` と、ブロックつきの `bytes`・`chars`・`codepoints`・`lines`・`split`・`scan`・`sub`・`gsub`
（`strValBlockO`・`strBlockO`）、`lines(sep)`・`lines(nil)`（`strNewElems`）。文字の並びの関数は StrBlockOps.lean。
書き換えできる String の `split`・`scan`・`sub`・`gsub` のブロックつき、`each_line("")`、ASCII でない文字列は意味論の対象外。
テストプログラム tests/programs/string_blocks.rb・string_block_specs.rb（定理の対象）と Spinel の誤りの回帰
（string_bytes_live_spinel_bugs.rb・string_lines_nil_spinel_bugs.rb・string_block_arg_spinel_bugs.rb）、
ランダムな差分テスト harness/str_block_check.rb（make check の str-block-check）。

## 信頼する基盤

`harness/ast.rb` の `BLOCK_SENDS`（`STRING_BLOCK_SENDS`）・`BLOCK_SENDS_WITH_ARGS`・`BLOCK_VALUE_UNUSED` と `OPEN_CLASSES` の String に
上のメソッドの名前を足した。
