# 添字の代入・upto・dump・書記素などの String のメソッド

docs/decisions/2026-12-13-string-misc.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`asciiGraphemes_flatten`** | 書記素をつなぐと元の並び（StrMiscLemmas.lean） |
| **`strUpdate_index`** | `s[i] = t`（0 ≤ i < 長さ）は i 番目の1文字を t にする |
| **`isAscii_strDump`・`strDump_plain`** | ASCII の文字列の `dump` は ASCII、英数字と空白だけなら引用符で囲んだだけ（128 文字を `decide +kernel` で調べる） |
| **Specs/StringMiscSpecs.lean** | `literal_call`（`s.dump` を返し、結果は ASCII）・`literal_plain` と全体の出力 |

## 主張の変更

凍結した定理の主張は変えていない。凍結していない `strOwnO` に、中身を読む前の引数 `raw` を足した（`[]=` の値に使う）。

## 意味論の範囲

書き換えできる String の `[]=`・ブロックつきの `upto`・`append_as_bytes`・`encode!`・`scrub!`、String の `dump`・`dedup`・`encode`・
`scrub`・`valid_encoding?`・`grapheme_clusters`・`each_grapheme_cluster`。文字の並びの関数は StrMiscOps.lean。
テストプログラム tests/programs/string_misc.rb・string_misc_specs.rb（定理の対象）と Spinel の誤りの回帰
（string_grapheme_crlf_spinel_bugs.rb・string_encode_self_spinel_bugs.rb・string_upto_break_spinel_bugs.rb・
string_aset_range_spinel_bugs.rb）、ランダムな差分テスト harness/str_misc_check.rb（make check の str-misc-check）。

## 信頼する基盤

`harness/ast.rb` の `SENDS`・`STRING_BLOCK_SENDS`・`OPEN_CLASSES` の String と、`harness/fresh_strings.rb` の `MUTATORS`・
`FRESH_CALLS`・`FRESH_ELEMS` に上のメソッドの名前を足した。
