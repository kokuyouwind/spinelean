# Struct の to_h のブロックと dig の TypeError、String の to_r・ブロックつき match・Enumerator、nil の to_r、MatchData・Regexp の残り（2026-12-16）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
docs/coverage/features.md の Struct・String・NilClass・MatchData・Regexp の「未・一部」と、前の PR（docs/decisions/2026-12-16-struct-regexp-string-rest.md）が
残したものから選んだ。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。評価器の規則（`eval`）は変えず、
メソッドの表と組み込みのメソッドの計算だけを足した。

## 足すもの

| 呼び出し | 意味論 | CRuby 4.0.4 |
| --- | --- | --- |
| `s.to_h { \|k, v\| ... }`（Struct・Data） | メンバーごとに名前の Symbol と値の2つをブロックに渡し、値が配列でなければ TypeError、長さが 2 でなければ ArgumentError、そうでなければ組を新しい Hash に入れる。値はブロックを呼ぶときに読む | `rb_struct_to_h` の `rb_hash_set_pair` |
| `s.dig(k, *rest)` の途中の値（Struct） | Array・Hash は組み込みの `dig`、nil は nil。`dig` を定義できない Symbol・true・false・Range・Proc は TypeError「C does not have #dig method」。ほかの値（Integer・Float・String・ユーザーのクラスのオブジェクト）は、クラスに `dig` があれば呼び、なければ同じ TypeError | `rb_obj_dig` の `rb_check_funcall_with_hook`・`no_dig_method` |
| `nil.to_r`・`nil.rationalize`・`nil.to_c` | `(0/1)`・`(0/1)`・`(0+0i)`（`rationalize` の引数は使わない） | `nilclass_to_r`・`nilclass_rationalize`・`nilclass_to_c` |
| `s.to_r`（String） | 先頭の空白・符号・数・`/` と分母を読み、読めなければ `(0/1)`。分母が 0 なら ZeroDivisionError（下） | `string_to_r` → `parse_rat` |
| `s.match(pat, pos) { \|m\| ... }`（String） | 当たれば MatchData をブロックに渡してその値、当たらなければブロックを呼ばずに nil。書き換えできる String でも同じ（MatchData は呼んだときの中身の複製を持つ） | `rb_str_match_m` |
| 書き換えできる String のブロックなしの `upto(e)`・`each_char` | 受け手の参照を覚えた Enumerator（`each_line` と同じ）。回すときの中身を読む | `RETURN_ENUMERATOR`。回すと `rb_str_upto_each` は始まりを複製し、`rb_str_enumerate_chars` は中身の複製を読む |
| `m.bytebegin(n)`・`m.byteend(n)`（MatchData） | `begin`・`end` と同じ（対象の文字列は ASCII だけなので、バイトの位置は文字の位置と同じ。`byteoffset` と同じ扱い） | `match_bytebegin`・`match_byteend` |
| `re.encoding`（Regexp） | US-ASCII（意味論の正規表現は固定のエンコーディングを持たず、中身は ASCII だけ。`fixed_encoding?` が偽なのと同じ前提） | `rb_reg_initialize` |

### String#to_r の読み取り

rational.c の `parse_rat`（`strict` でない形）と `read_num`、bignum.c の `rb_int_parse_cstr`（10進・`RB_INT_PARSE_UNDERSCORE` だけ）を
`lean/SpinelSem/StrToROps.lean` に写した。細かいところも CRuby のとおりにした:

- 先頭が `0` の数字は、`0` と `_` を読み飛ばす繰り返しがある。そこでは数字でない文字の前の `_` も読むので、`"0_.5"` は `(1/2)` だが `"1_.5"` は `(1/1)`
- 指数の `e` の後ろの数字が読めないと、指数を使わずに続きを読む（`"1e/2"` は `(1/2)`）。小数点の後ろが読めないときも同じ（`"1./2"` は `(1/2)`）
- 分母は符号を読まない（`"6/-2"` は `(6/1)`）。分母が 0（`"1/0.0"` も）なら ZeroDivisionError「divided by 0」

10 の累乗を掛ける・割る指数の大きさが 10000 を越えるものは意味論の対象外にした（CRuby は大きな数を作るか Float を返す）。
数字・`_`・`.`・`e`・`E`・符号・`/`・空白・`x` からなるランダムな文字列 2 万件で、CRuby 4.0.4 と結果が一致した（対象外にした 7 件を除く）。

Spinel の Rational は int64 の組なので、Spinel モードでは分子・分母が 2^31 以上になるものを意味論の対象外にした（`Rational()` と同じ大きさ）。

### dig の続き

前の PR では、Struct の `dig` が途中の値に `v.dig(残り)` を呼んでいたので、Integer などの値では「Integer#dig がない」として意味論の対象外だった。
CRuby の `rb_obj_dig` は `dig` を持たない値に TypeError を出す。spinelean の Ruby はクラスに `method_missing`・`respond_to?`・`respond_to_missing?` を
定義させない（`reservedMethodNames`）ので、`dig` があるかはメソッドの表で決まる。そこで続きを内部のメソッド `%dig`（`digOn`）にし、`objIntrospect` が
表の `C#dig` を呼ぶか TypeError にする。Array・Hash の `dig`（`digO`）の途中の Integer などは前と同じく意味論の対象外のまま
（`digO` はメソッドの表を持たない）。

## 入れなかったもの

- Struct の `sort { |v| v }`: Array と同じく対象外のまま（ブロックが全前順序にならない比べ方で、結果が qsort の比べる順しだい）
- 書き換えできる String のブロックつきの `scan`・`split`・`sub`・`gsub`・`sub!`・`gsub!`・`unpack` と、ブロックなしの `gsub(pat)`（Enumerator）:
  CRuby はブロックが受け手を書き換えたかを中身の置き場所で調べる（`str_mod_check`）ので、値から決まらない
- `String#to_c`、`String#encoding`・`b`（`1.to_s.encoding` が US-ASCII になるなど、値の作られ方で決まる）
- 引数つきの `nil.rationalize(x)`: 意味論は引数を使わずに `(0/1)` を返すが、`harness/ast.rb` は `rationalize` を引数なしのときだけ読む（Float#rationalize の引数の扱いのため）ので、書けるのは引数なしだけ
- Proc の `source_location`（Proc の値が書いた行を持たない。計測の書き方を変えても意味論に入らないので、計測はそのまま）

## Spinel との違い

- `S.new(1, 0).dig(:a, 0)` は CRuby では TypeError（Integer does not have #dig method）だが、Spinel（固定版）は NoMethodError。
  ユーザーのクラスの `dig` も呼ばない（`2026-12-16-struct-dig-no-dig.md`）
- ブロックつきの `"hello".match("l") { }` を Spinel（固定版）はコンパイルできない。`"hello".match(/l/, 3) { }` は位置を使わずに
  当たり、`"hello".match("l", 3) { }` は NoMethodError（`2026-12-16-string-match-block-string.md`）
- 書き換えできる String のブロックなしの `upto` を、Spinel（固定版）は作ったときの中身から数える（`2026-12-16-string-upto-enum-snapshot.md`）
- Struct の `to_h` のブロックが配列でない値・長さの違う配列を返すプログラムを、Spinel（固定版）はコンパイルできない（型が合わない。
  spinelean の Ruby の外として `# spinel-refuses:` で扱う）

バグの3件は非公開の Artifact「Spinel バグ報告の下書き」に足した。

## 確かめたこと

テストプログラムで CRuby・Spinel・意味論を比べる。

- Spinel と一致するもの: tests/programs/struct_to_h_block.rb・nil_to_r.rb・string_to_r.rb・string_enum_mutable.rb・string_match_block.rb
- Spinel のバグの回帰: struct_dig_no_dig_spinel_bugs.rb・string_match_block_spinel_bugs.rb・string_upto_mutable_spinel_bugs.rb
- Spinel がコンパイルを断るもの: struct_to_h_block_errors.rb

String#to_r は上のランダムな文字列でも CRuby と比べた（テストプログラムには入れていない）。
