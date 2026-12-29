# とても小さい Float の `%f` を読む（2026-12-29）

docs/decisions/2026-12-29-format-subnormal.md

## 信頼する基盤

- `harness/library_sources/format.rb` は、非正規化数を小数点以下 300 桁未満の `%f` で出すとき 0 と答える（前は対象外で止めた）
- `harness/library_sources/stdio.rb`・`files.rb` の `printf_on` は、できた文字列を `printf("%s", s)` で渡す
- `harness/library_sources/files.rb` の空の書き込みは、位置も中身も変えない
- `harness/library_sources/sockets.rb` は、TCP で確かに届いている長さを数え、それを越えて届いた分だけを読む形を対象外で止める
- `harness/ast_block_pass.rb` は、`o.each_with_index(x, &b)`・`each_entry` の b が nil なら対象外で止める
- `harness/source_rewrite_convert.rb` の `update(*xs)`・`merge!(*xs)` は、受け手が Hash のときだけ値を1つずつ渡す
- `harness/library_sources/stdio.rb` の `puts` は、自分を含む配列の中にその配列がまた出てきたら `[...]` を出す
