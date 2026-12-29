# とても小さい Float の `%f` を読む（2026-12-29）

docs/decisions/2026-12-29-format-subnormal.md

## 信頼する基盤

- `harness/library_sources/format.rb` は、非正規化数を小数点以下 300 桁未満の `%f` で出すとき 0 と答える（前は対象外で止めた）
- `harness/library_sources/stdio.rb`・`files.rb` の `printf_on` は、できた文字列を `printf("%s", s)` で渡す
- `harness/library_sources/files.rb` の空の書き込みは、位置も中身も変えない
