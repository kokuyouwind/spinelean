# ASCII だけの String の encoding

docs/decisions/2026-12-23-string-encoding.md

## 補題と定理

- `StringEncodingLemmas.lean`
  - `dispatchO_encoding_utf8`: UTF-8 として作った String の `encoding` は、中身によらず、どちらのモードでも UTF-8
  - `dispatchO_encoding_us_ascii`・`dispatchO_to_s_encoding_int`: US-ASCII として作った String は、CRuby モードで US-ASCII、Spinel モードで UTF-8
  - `dispatchO_encoding_nonascii`: ASCII でない文字を含めば、作り方によらず UTF-8
  - `strEncodingE_mode`: 2つのモードの答えが違うのは、US-ASCII として作った ASCII だけの String のときちょうど
- `Specs/Utf8Label.lean`: `label_call`（`label(s)` は、どんな String `s` にも `s` そのものを返す。encoding の名前をつける枝には入らない）、
  全体の出力 `program_output`

どれも、読み込みで「UTF-8 と言い切れる」とした String についての主張。その判定が正しいことは証明しておらず、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

作り方の分かる ASCII だけの String の `encoding`、`StringIO#external_encoding`、定数 `Encoding::UTF_8`・`US_ASCII`・`ASCII`・`ASCII_8BIT`・`BINARY`、
`force_encoding`・`encode` にこの定数を渡すもの、Encoding の `puts` と式展開。テストプログラムは tests/programs/string_encoding.rb・
string_encoding_us_ascii.rb（Spinel の仕様差）・utf8_label.rb。

## 信頼する基盤

`harness/string_encoding.rb`（String の作り方をたどる解析）が加わった。誤って UTF-8 と言い切ると、意味論が CRuby と違う `encoding` を答える。
支えは `make check` の `string-encoding-check`（メソッドの表の総当たり、ランダムなプログラムでの解析と CRuby の照合、CRuby・Spinel・意味論の差分テスト）。
`encoding`・`external_encoding` を呼ばないプログラムの読み方は変わらない。
