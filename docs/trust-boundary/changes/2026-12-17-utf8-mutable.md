# 段階 U3: 配列を作る String のメソッドとバイト、書き換えできる String も UTF-8 に

docs/decisions/2026-12-17-utf8-mutable.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `utf8EncodeChar_ascii`・`utf8Encode_ascii`・**`strBytes_ascii`**・`strByteVals_ascii` | `StrBlockLemmas.lean`。ASCII の文字列の UTF-8 のバイトは文字の番号の並び（Lean の `String.utf8EncodeChar` から示した） |
| `strBlockItems_each_byte_utf8`・`strBlockItems_each_codepoint`・`strBlockItems_each_line_utf8`・`strBlockItems_scan_utf8` | `StrBlockLemmas.lean`。ブロックつきの `each_byte`・`each_codepoint`・`each_line`・`scan(t)` が渡す値（ASCII の前提なし） |
| **`byte_sum_call_utf8`**・**`line_count_call_utf8`**・**`bracket_call_utf8`** | `Specs/StringBlockSpecs.lean`（tests/programs/string_block_specs.rb）。`byte_sum(s)` は UTF-8 のバイトの和、`line_count(s)` は行の数、`bracket(s, t)` は `gsub(t, "[" + t + "]")` と同じ（どれも ASCII の前提なし） |

## 主張の変更

凍結した主張は変えていない。弱めた主張はない。次の補題・定理は、ASCII の前提を外した版の系として残した（主張は同じで、
使わなくなった前提の名前だけ `_h` などにした）: `strBlockItems_each_byte`・`strBlockItems_each_line`・`Specs/StringBlockSpecs` の
`byte_sum_call`・`line_count_call`・`bracket_call`。`Specs/StringBlockSpecs` の補助の `bsum` は文字の並びから自然数の並びの和に変え、
`bsum_le`・`bsum_full` は使わなくなったので消した。

## 意味論の範囲

- `partition(t)`・`rpartition(t)`・`scan(t)`（ブロックつきも）・`lines`・`each_line`（区切りの String も）は、レシーバと t が ASCII でなくてもよい。
  書記素と、正規表現の `partition`・`rpartition`・limit つきの `split` は ASCII の文字列だけのまま（`strNewElemsAscii`）
- `bytes`・`each_byte` は UTF-8 のバイト、`codepoints`・`each_codepoint` は文字の番号（ASCII でない文字列も）
- 書き換えできる String: `each_byte`・`bytes` はいまの中身の UTF-8 のバイトを読みながら回す（中身が ASCII でなくなっても対象外にしない）。
  `each_codepoint`・`codepoints` は、呼んだときの中身が ASCII でなければ呼んだときの文字の番号を回す（CRuby 4.0.4 の `rb_str_enumerate_codepoints`）。
  `slice!(t)` と、t が見つからない `sub!`・`gsub!` の nil は ASCII でなくてもよい
- 差分テスト: `tests/utf8_probes/mutable.txt`（91 式）を足した。`make utf8-check` は 417 個の式のうち、読めない 19、意味論が CRuby と一致 331、
  意味論の対象外 67、意味論が違う 0（U2 のときは 326 個で一致 235・対象外 72）。Spinel だけが CRuby と違う5つのうち、書き換えできる String の
  `each_byte`・`each_codepoint` の中で中身を伸ばすもの2つは、既存の下書き（`each_byte` が呼んだときの中身を回す）と同じ
- `harness/utf8_check.rb` に `--file NAME`（tests/utf8_probes/NAME.txt だけを読む）を足した

## 信頼する基盤

変えていない。
