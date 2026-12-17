# ASCII でない文字（UTF-8）を含む文字列の試作

docs/decisions/2026-12-17-utf8-strings.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`reverse_rb_utf8`**・**`palindrome_rb_utf8`** | tests/programs/palindrome.rb の `reverse`・`palindrome?` の仕様を、ASCII の前提なしに（UTF-8 の文字列で）示した。元の `reverse_rb`・`palindrome_rb` はこれらの系 |
| `utf8ByteSize_of_ascii` | ASCII の文字列では UTF-8 のバイトの数は文字の数（`bytesize` の橋渡し） |
| `strLit_run_utf8`・`denoteArgs_str_utf8` | 文字列リテラルは ASCII でなくてもそのまま値になる |

## 主張の変更

`Specs/StringRangeSpec.letters_call` に前提 `hy : y.toNat < 128` を、補題 `strWalkInit_chr` に両端が ASCII の前提を足した（弱める変更。
2026-12-17 にユーザーが承認）。凍結した主張（`Correct.lean`）は変えていない。

## 意味論の範囲

- 文字列リテラルは正しい UTF-8 ならどれも値になる（`evalStr`）
- `succ`・`next` と、`succ` で進む String の Range は、ASCII でない文字列なら意味論の対象外。1文字どうしの Range を文字の番号で進むのは両端が ASCII のときだけ
- `strSendMore` の `strip`・`chomp`・`chop`・`chr`・`slice`・`[]`・`ljust`・`rjust`・`center`・`eql?`・`===`・`to_str`・`intern`・`bytesize`・`getbyte`・`ascii_only?` は、
  レシーバが ASCII でなくてもよい。`bytesize`・`getbyte` は UTF-8 のバイトで数える
- 差分テスト `make utf8-check`（harness/utf8_check.rb、tests/utf8_probes/probes.txt）

## 信頼する基盤

`harness/ast.rb` の `string_value`: 読むリテラルを「ASCII だけ」から「正しい UTF-8」に広げた（正しくないバイト列は読まない）。
