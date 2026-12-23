# 正しくない UTF-8 のリテラルと、バイト列の String のメソッド

docs/decisions/2026-12-24-byte-literals.md

## 補題と定理

- `ByteStrLemmas.lean`
  - `bytesUtf8?_strBytes`: 文字列の UTF-8 のバイトを読み直すと、元の文字列になる
  - `dispatch_str_b`・`dispatch_bytes_push`・`dispatch_bytes_force_utf8`: `s.b`、ASCII-8BIT の String への `<<`、`force_encoding("UTF-8")` の結果
- `RubyMLemmas.lean`: 二項演算の補題 `binop_str_sref`・`binop_sref_int`・`binop_sref_str`（片方が String の参照）、`binop_r_int_any` など（値の形が
  決まらないとき）、`strBinO_of_noStrRef`
- `Specs/ByteRebuild.lean`: `rebuild_call`（どんな文字列 `s` も、UTF-8 のバイトを1つずつ ASCII-8BIT の String に書き写して UTF-8 に戻すと、`s` を
  中身にした書き換えできる新しい String になる。途中のバイト列は UTF-8 として正しいとは限らない）、全体の出力 `program_output`

## 主張の変更

`Correct.lean` の凍結した主張と、`Specs/` の仕様の主張は変えていない。意味論の範囲が広がったので、次の補題の主張が変わった。

- `binop_str`・`binop_r_int`・`binop_r_str` に、相手の値が String の参照でないという前提（`NoStrRef`。値の形からインスタンスで決まる）を足した。
  前の主張は「バイト列の String との演算は意味論の対象外」を含んでいて、今は値になるため。String の参照には上の `strBinO` の補題を使う
- `evalSend_chr`・`evalSend_chr_range`: メソッドの名前が `"chr"` から内部の `"%chr"` に変わった（`Integer#chr` が引数にエンコーディングをとるため）

## 意味論の範囲

UTF-8 として正しくない文字列のリテラル、バイト列の String の連結・比較・`*`・`join`・式展開・`<<`・`prepend`・`replace`・`setbyte`・`unpack`・`unpack1`・
`chars`・`each_char`・`each_byte`・`[]`・`reverse` など、`Integer#chr` の 128 以上とエンコーディングの引数、`String#setbyte`、`append_as_bytes` の 128 以上、
`join`・`inspect`・`chr` の結果の `encoding`。

## 信頼する基盤

- `harness/ast.rb` の `string_literal`（リテラルのバイトを並べる）と `utf8_write`（`%utf8` の印をつける）
- `harness/string_encoding.rb` の解析が、`encoding` の答えだけでなく、`append_as_bytes`・`setbyte`・`<<` の結果にも使われるようになった
- 文字列の `inspect` の encoding は、UTF-8 のロケールで起動することを前提にする
