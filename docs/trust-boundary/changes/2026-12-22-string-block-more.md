# 書き換えできる String のブロックつきの gsub!・scan・split など

docs/decisions/2026-12-22-string-block-more.md

## 補題と定理

- `StrBangBlockLemmas.lean`: `gsub_bang_const`（ブロックがいつも同じ文字列 `r` を返すなら、`s.gsub!(t) { r }` は受け手の中身を
  `charsGsub t r s` に書き換えて受け手を返し、`t` がなければ何もせずに nil）、`charsGsub_of_absent`（`t` がなければ `charsGsub` は元のまま）と、
  読んでいる間の印 `strLock` をつけて外す補題
- `Specs/StringMask.lean`: `mask_call`（`mask!(s, t, r)` は、`t` が現れるかによらず受け手の中身を `charsGsub t r s` にして、受け手そのものを返す）、
  全体の出力 `program_output`

## 主張の変更

凍結した主張は変えていない。既存の補題の1つに前提を足した（意味論の誤りを直したため。既存の使い方ではいつも成り立ち、呼び出しは自動で埋まる）。

| 補題 | 変更前 | 変更後 | 理由 |
| --- | --- | --- | --- |
| `plain_nextOkNil` | 受け手が Enumerator・Hash・配列・StringIO でなければ `%next_ok` は nil | 前提 `isAV v "String" = false ∨ ∃ s, v = .str s` も（書き換えできる String でない） | 書き換えできる String の Enumerator の `next` は、最初の `next` のあとに中身が変わっていたら対象外にした |

`enum_rewind`（受け手が String の場合を分けた）・`strGsubBlkO_const_utf8`・`dispatchO_of_userTarget` などは証明だけを直した。

## 意味論の範囲

`HeapObj` に `strLock`（ブロックつきのメソッドが読んでいる途中の String）を足した。足した範囲は、書き換えできる String のブロックつきの
`scan`・`split`・`gsub`・`unpack`・`gsub!`・`sub!`、`$~`・`$1` を読むブロック、組のある正規表現の `scan` の `|a, b|`、ブロックなしの `gsub!`（`each { }`・
`size`・`inspect`）と書き換えできる String の `gsub`、`Hash`・`Array` の `fetch_values` のブロック。ブロックが受け手を書き換えるのは意味論の対象外で、
`gsub!`・`sub!`・`scan` で長さが変わるときだけ RuntimeError。

誤りの修正: `gsub`・`sub` のブロックの値を呼ぶたびに文字列にする。書き換えできる String の Enumerator の `next` は、最初の `next` のあとに
中身が変わっていたら対象外（前は CRuby と違う値だった）。

テストプログラム tests/programs/string_block_bang.rb・regexp_block_last_match.rb・fetch_values_block.rb・string_gsub_bang_enumr.rb・string_mask.rb・
string_block_break_spinel_bugs.rb・string_scan_modify_spinel_bugs.rb、ランダム差分テスト harness/str_block_check.rb。

## 信頼する基盤

`harness/ast.rb` が、`$~` を読むスコープのブロックつきの `gsub`・`sub`・`gsub!`・`sub!`・`scan` を、`$~` への代入とブロックに MatchData を渡す
内部のメソッドの呼び出しに読むようにした（読み替えが増えた）。
