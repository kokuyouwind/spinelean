# UTF-8 の中身の StringIO と、StringIO・String#to_c の残り

docs/decisions/2026-12-20-stringio-utf8.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`strToCSpinelOk_of_all`** | 前の条件（数字・符号・`i`・空白だけの文字列）は、広げた条件 `strToCSpinelOk` を満たす（StrToCLemmas.lean） |
| **`strNumSend_to_c_spinel`** | `strToCSpinelOk` を満たし部分が int64 に入る Integer の組に読める文字列の `to_c` は、Spinel モードでも CRuby モードと同じ値（StrToCLemmas.lean） |

## 主張の変更

凍結した主張・既存の補題の主張は変えていない。

## 意味論の範囲

StringIO の中身に正しい UTF-8 を許した（位置はバイト、`getc` は UTF-8 の1文字、`read(n)` は中身によらず ASCII-8BIT で `puts`・`print`・`write` はそのバイトを出す（`to_s`・式展開は ASCII だけ）、書き込みと `truncate` は
文字の境目だけ）。文字の途中から文字で読む操作は対象外（CRuby が切り出したものに「正しい UTF-8」の印を写すため）。`seek(off, whence)`、
`grep`・`grep_v`、`lazy` を足し、閉じた StringIO の `seek` を対象外にした（前は位置を変えていた。CRuby は IOError）。Spinel モードの `String#to_c` を
数を続けない文字が後ろにある文字列に広げた。StringIO の上の Lazy の段のブロックなしの `eager` は対象外（その Enumerator の `next` は回し直すたびに StringIO の位置から読むため）。テストプログラム tests/programs/stringio_utf8.rb・stringio_read_n_spinel_bugs.rb、
ランダム差分テスト `harness/stringio_check.rb --utf8`。
