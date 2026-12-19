# String をバイト列＋エンコーディングで持つ（壊れた UTF-8 と ASCII-8BIT）

docs/decisions/2026-12-19-byte-strings.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `strBytes_lt`・`strBytes_length`・`strBytes_of_bytesUtf8`・`bytesUtf8?_nil`・`bytesSlice2_zero` | `ByteStrLemmas.lean`。`String` の UTF-8 のバイトは 256 未満で、数は `utf8ByteSize`。正しい UTF-8 と読めたバイト列は、読んだ文字列のバイトに戻る |
| `mkBytesO_utf8_some`・`mkBytesO_utf8_none` | `ByteStrLemmas.lean`。`byteslice` などが結果を作るとき、正しい UTF-8 なら `.str`、壊れていればヒープ末尾のバイト列 |
| `dispatch_str_bytesize`・`dispatch_str_valid_encoding`・`dispatch_str_byteslice0`・`dispatch_bytes_valid_encoding` | `ByteStrLemmas.lean`。`.str` の `bytesize`・`valid_encoding?`・`byteslice(0, n)` と、壊れたバイト列の `valid_encoding?`（false） |
| `byteEqE_noOut` | `BlockRunLemmas.lean`。バイト列の String を含む `==` は出力を変えない（`eqH_noOut` の証明に使う） |
| **`truncate_bytes_spec`**・`tval_mk` | `Specs/ByteTruncate.lean`（tests/programs/byte_truncate.rb）。`truncate_bytes(s, n)` は壊れていない文字列を返し、そのバイトは `s` のバイトの先頭 `k ≤ n` バイトで、`k` より長く `n` 以下の先頭はどれも正しい UTF-8 でない（いちばん長い） |
| `program_output` | `Specs/ByteTruncate.lean`。byte_truncate.rb 全体の出力 |

## 主張の変更

凍結した主張は変えていない。弱めた主張はない。`eqH_noOut`（BlockRunLemmas）は主張はそのままで、`eqH` の
バイト列の String の枝を足したので証明に `byteEqE_noOut` の場合を足した。`SpecSupport` の `strArrNames` の場合分けは
名前が2つ増えた（`byteslice`・`b`）ので `rfl` の数だけ増やした。

## 意味論の範囲

- ヒープのオブジェクトに `HeapObj.byteStr (e : StrEnc) (bs : List Nat)` を足した。`.str` は正しい UTF-8 の文字列のまま、
  壊れた UTF-8 と ASCII-8BIT の文字列だけをバイト列で持つ。正しい UTF-8 になる UTF-8 のバイト列は `.str` に戻す（`mkBytesO`）
- `byteslice(i)`・`byteslice(i, len)` は ASCII でない文字列でも、文字の途中で切れても値を返す（前は ASCII の文字列だけ）
- バイト列の String で `valid_encoding?`・`bytesize`・`length`・`size`・`ascii_only?`・`bytes`・`getbyte`・`byteslice`・`b`・`dup`・
  `encoding`・`inspect`・`eql?`・`==`・`force_encoding`・`scrub`（引数なしと String）を写した。`inspect` は CRuby と同じく壊れたバイトを `\xHH` で書く
- `.str` に `b`（ASCII-8BIT のコピー）・`force_encoding`（UTF-8 はそのまま、ASCII-8BIT はバイト列に書き換え）・`encoding`（ASCII でない文字列）を足した
- 壊れた UTF-8 の String で、CRuby が例外にするメソッドは同じ例外にする: `=~`・`match`・`match?`・`scan`・`split`・`count`・`delete`・
  `squeeze`・`tr`・`tr_s` は ArgumentError（invalid byte sequence in UTF-8）、`upcase`・`downcase`・`capitalize`・`swapcase`・`casecmp?` は
  ArgumentError（input string invalid）、引数なしの `strip`・`rstrip` は Encoding::CompatibilityError。例外のクラスに `EncodingError`・
  `Encoding::CompatibilityError` を足した
- 壊れた UTF-8 の `to_sym`・`intern` は EncodingError、バイト列の String への `=~ "s"`（右がバイト列の String でも）は TypeError（type mismatch: String given）
- 上の例外は、CRuby が先に引数を調べて別の例外にする形を除く（`byteBadArgsOk`）。引数の数の誤り、`match("h", "x")` の位置の型、
  正規表現の記号を含む String のパターン（`match("[")` は RegexpError が先）は意味論の対象外
- ヒープにバイト列の String があっても、`sort` のブロックなどの「ヒープが変わっていないか」の比較（`HeapObj.same`）と、生成する証明の
  状態の比較（`HeapObj.beqNP`）が同じバイト列を同じとみなす。書き換えできる String の `each_byte` の途中で `force_encoding("BINARY")` しても回り続ける
- 対象外のまま: バイト列の String と `.str` の `+`・`<=>`・連結・式展開・`puts`、`chars`・Hash のキー・`join` など
- 差分テスト: `tests/utf8_probes/bytes.txt`（132 式）を足した。`harness/utf8_check.rb --file bytes` は、読めない 6、意味論が CRuby と一致 98、
  意味論の対象外 28、意味論が違う 0。Spinel だけが CRuby と違う 13 は下書き `reports/2026-12-19-broken-utf8-no-error.md`（束 T69）。
  回帰テスト tests/programs/spinel_bug_broken_utf8_no_error.rb

## 信頼する基盤

変えていない。UTF-8 として正しいかは Lean の core の `String.fromUTF8?` で決め、文字の区切りは CRuby の `enc/utf_8.c` の表を写した `u8Step` で決める。
