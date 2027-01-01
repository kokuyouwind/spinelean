# String の同一性と書き換えを、もっと多くの式で追う

docs/decisions/2027-01-01-string-sharing.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs/SharedLabels.program_output` | tests/programs/shared_labels.rb の全体の出力（bin/spinelean が作る） |
| `Specs/SharedLabels.append_shared` | `b << t` の後は、同じ番地の String の中身が `s ++ t` になる |
| `Specs/SharedLabels.message_of_shared` | 例外に渡した String の文は、渡したときの中身。String の中身は変わらない |
| `chr_utf8_out`（CodepointLemmas.lean） | 0x110000 から 2^32 - 3 までの番号の `chr("UTF-8")` は、CRuby と Spinel で同じ例外 |
| `chr_utf8_uint_edge`（CodepointLemmas.lean） | 4294967294 と 4294967295 では、CRuby だけが `invalid codepoint` の文にする |

## 主張の変更

なし。凍結した主張も、前からある補題の主張も変えていない。直したのは証明の中だけ（`DenoteProof.lean`・
`StrBangBlockLemmas.lean`・`BlockRunLemmas.lean`・`Specs/DefaultName.lean`・`Specs/TaggedName.lean`）。対象の Ruby のファイル 12 本は、読み方が変わったので
`FromRuby/` を作り直した（全体の出力の定理の主張は同じ）。

## 意味論の範囲

- 例外の文・`%` と `format` の引数・`join` の区切り・`gsub` と `scan` の凍結したパターン・Range の端に渡した、書き換えできる String
- `partition`・`rpartition`・`slice!`・`uniq!`・`union` が返す String の同一性
- バイト列の String の、ブロックつきの `split`
- Proc・Method・Mutex・クラスの `freeze` と `frozen?`、`Proc#dup`
- `<<`・`concat` に渡す、文字にならない番号の RangeError（4294967294 と 4294967295 の文は CRuby と Spinel で違い、モードで分ける）
- 新しく対象外にした形: US-ASCII かもしれない String への、ASCII でないバイトの `append_as_bytes`（CRuby モード）、`Proc#dup` した Proc どうしの
  `==`、例外の文にした String の `+x`

## 信頼する基盤

- `harness/fresh_strings.rb`・`harness/string_flow.rb`: String を書き換えるプログラムでは、String を作る式のほぼすべてを包む（大きな
  回数の繰り返しがあるときは前と同じ）
- `harness/ast.rb`: `String.new`、計算した ASCII の文字列が US-ASCII でありうるかの印（`%ascii_any`）、クラスの `freeze`、正規表現の `frozen?`
- 検査: `string-identity-check`（`harness/string_identity_check.rb`）に、この変更で読めるようになった形を足した
