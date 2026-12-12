# ブロックをとる String のメソッド（2026-12-12）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
文字の集合・置き換えの String のメソッド（docs/decisions/2026-12-12-string-edits.md）で「入れなかったもの」に挙げた、
ブロックをとるものを足す。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 足すもの

| メソッド | 渡す値と値 | CRuby 4.0.4 |
| --- | --- | --- |
| `each_byte`・`each_codepoint`・ブロックつきの `bytes`・`codepoints` | 文字の番号。受け手を返す。書き換えできる String では毎回いまの長さと中身を読む（ブロックが足した文字も渡す） | `rb_str_enumerate_bytes`（ASCII の文字列の `codepoints` も同じ） |
| ブロックつきの `chars` | 1文字の String。受け手を返す。書き換えできる String では呼んだときの中身を回す（`each_char` と同じ） | `rb_str_enumerate_chars` |
| `each_line`・ブロックつきの `lines`（引数なし・空でない String・nil） | 区切りの後ろで分けた行（区切りは前の行に残す。nil なら全体を1行、空の String でも1行）。受け手を返す。書き換えできる String では呼んだときの中身を回す | `rb_str_enumerate_lines`（`rb_str_new_frozen` の複製を読む） |
| `lines(sep)`・`lines(nil)` | 上の行の配列 | |
| ブロックつきの `split`・`split(sep)`・`scan(t)` | 配列にしたときの要素を順に。受け手を返す | |
| ブロックつきの `gsub(t)`・`sub(t)`（t は String） | t が現れるたびに（`sub` は最初だけ）t を渡し、ブロックの値を式展開と同じに文字列にして置き換えた新しい String。t がなければブロックを呼ばずに複製 | `str_gsub`・`rb_str_sub_bang`（`rb_obj_as_string`） |

`break` で抜けたら、その値が呼び出しの値（ほかのブロックつきの組み込みのメソッドと同じ）。

## 入れなかったもの

- 書き換えできる String の `split`・`scan`・`sub`・`gsub` のブロックつき: CRuby はブロックが受け手を書き換えると RuntimeError
  （`string modified`）にするが、それは中身の置き場所と長さが変わったかで決まり、意味論の値からは決められない
- `each_line("")`（段落ごとに分ける）・`chomp: true`、`each_grapheme_cluster`、ブロックなしの `each_byte`・`each_line` など（Enumerator）、
  `sub!`・`gsub!` のブロックつき、`&:sym` で渡す形、`String#upto` の残り
- 正規表現を使うもの（`=~`・`match`・正規表現の `scan` など）と `unpack`

## 意味論に入れる場所

- 文字の並びの関数は新しいファイル `StrBlockOps.lean`（`charsLinesSep`・`gsubPieces`・`interleave`）
- 書き換えのない String（`.str`）は `strValBlockO`。`blockSendO`・`stepMoreO`・`hashBangSendO` と続く場合分けの最後
  （これまで意味論の対象外だったところ）から呼ぶので、`blockSendO` の大きな match には触れていない。渡す値の並びは `strBlockItems`、
  `gsub`・`sub` は `strGsubBlkO`
- 書き換えできる String（`.ref "String"`）は `strBlockO` に場合を足した。いまの中身を読む `each_byte` などは `refByteNext`
  （中身が ASCII でなくなったら止めて、`refAsciiEndO` が意味論の対象外にする）、呼んだときの中身を回すものは `strSnapItems`
- `builtinMethodNames` の String に `each_byte`・`each_codepoint`・`each_line` を足した（String を開いてこの名前を定義させない）。
  `strNewElems` に `lines(sep)`・`lines(nil)` を足した（`strLinesArg`）
- `harness/ast.rb` の `BLOCK_SENDS` に `STRING_BLOCK_SENDS` を、`BLOCK_SENDS_WITH_ARGS` に引数をとるものを、
  `BLOCK_VALUE_UNUSED` に `gsub`・`sub` のほかを足した

## Spinel との差

harness/str_block_check.rb（固定シード 1 の 300 個の呼び出し）で、次のほかは Spinel が CRuby と同じ値を返した。
ブロックの中で受け手を書き換える形（`--cruby-only`）は CRuby と意味論だけを比べた。下書きは非公開 Artifact の
reports/2026-12-12-str-each-byte-snapshot.md（3つをまとめた）。

- 書き換えできる String の `each_byte`・`bytes`・`each_codepoint`・`codepoints` で、Spinel は呼んだときの中身だけを渡す
  （CRuby はブロックが足した文字も渡し、`replace("")` で止まる）。回帰は tests/programs/string_bytes_live_spinel_bugs.rb
- 空の String の `each_line(nil)` で、Spinel は何も渡さない（CRuby は `""` を1行として渡す）。回帰は string_lines_nil_spinel_bugs.rb
- ブロックで受け手を書き換える `each_char`・`chars` などの呼び出しを、そのままメソッドの引数にすると、Spinel は呼んだときの中身を渡す
  （代入してから渡すと CRuby と同じ）。回帰は string_block_arg_spinel_bugs.rb
- `gsub(t) { break v }` は Spinel がコンパイルを拒む（ブロックの値を使う組み込みのメソッドの `break`。T16 と同じ形）

凍結した定理の主張は変えていない。
