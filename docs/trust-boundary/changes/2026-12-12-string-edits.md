# 文字の集合・置き換え・数の読み取りの String のメソッドと、書き換える `!` のメソッド

docs/decisions/2026-12-12-string-edits.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`evalSend_str_count`・`evalSend_str_delete`・`evalSend_str_tr`・`evalSend_str_gsub`** | `count`・`delete`・`tr`・`gsub` を `evalSend` に当てた形（StrEditLemmas.lean） |
| **`filter_length_add_not`** | 集合に入る文字の数と入らない文字の数の和は元の長さ（`count` と `delete`） |
| **`charsTr_length`** | `tr` は長さを変えない |
| **`charsLines_flatten`・`charsLines_ends`** | `lines` の行をつなぐと元の文字列、最後のほかの行は `\n` で終わる |
| **`charsTr_rot13_rot13`・`rot13Char_lt`** | ASCII の文字の並びは `tr("A-Za-z", "N-ZA-Mn-za-m")` で2回写すと元に戻り、結果も ASCII（128 文字をカーネルが `decide +kernel` で調べる） |
| **Specs/StringEdits.lean** | `vowels_call`・`consonants_call`・`vowels_add_consonants`（母音の数と母音を除いた長さの和は元の長さ）・`rot13_call`・`rot13_rot13`（ROT13 を2回呼ぶと元の文字列）・`snake_call` と全体の出力 |

`dispatchO_str`・`dispatch_str`・`dispatch_of_noObj` に前提 `strArrNames.contains f = false`（省略すれば `decide`）を足した
（配列を作る String のメソッドが増えたため。結論は同じ）。`userTarget_*`（SpecSupport.lean）・`freshO_str_fresh`（FreshResultLemmas.lean）・
`dispatch_cmp`（RubyMLemmas.lean）・Specs/Palindrome.lean の証明を、表が長くなった分だけ直した（主張は同じ）。

## 主張の変更

凍結した定理の主張は変えていない。`dispatchO_str`・`dispatch_str`・`dispatch_of_noObj` は凍結していない補題で、
前提を1つ足した（省略できる自動の前提で、名前がリテラルなら `decide` か `simp` が示す）。

## 意味論の範囲

String のメソッド `count`・`delete`・`squeeze(set)`・`strip(set)`・`lstrip(set)`・`rstrip(set)`・`tr`・`tr_s`・`sub`・`gsub`・`match?`・
`byteindex`・`byterindex`・`byteslice`・`s[i, len]`・`slice(i, len)`（`strSendMore`）、`hex`・`oct`・`to_i(base)`・`sum`（`strNumSend`）、
`bytes`・`codepoints`・`lines`・`partition`・`rpartition`・`scan`（`strAllocO`）、書き換えできる String の `strip!` から `slice!` まで（`strOwnO`）。
文字の並びの関数は StrEditOps.lean。`\` を含む集合・`tr` の引数・置き換え、正規表現で特別な文字を含む `match?` の引数、ASCII でない文字列は
意味論の対象外。テストプログラム tests/programs/string_edits.rb（定理の対象）・string_tr_dup_spinel_bugs.rb（Spinel の誤りの回帰）と、
ランダムな差分テスト harness/str_edit_check.rb（make check の str-edit-check）。

## 信頼する基盤

`harness/ast.rb` の `SENDS` と `OPEN_CLASSES` の String に上のメソッドの名前を、`harness/fresh_strings.rb` の `MUTATORS` に `!` のメソッドを、
`FRESH_CALLS` に新しい String を返すものを、`FRESH_ELEMS`・`ARRAY_MAKERS` に配列を返すものを足した。
