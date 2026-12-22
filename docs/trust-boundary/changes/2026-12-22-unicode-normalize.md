# String の正規化と、ASCII でない文字列の書記素

docs/decisions/2026-12-22-unicode-normalize.md

## 補題と定理

- `UnicodeNormLemmas.lean`
  - `ucDecompose_eq`: `ucSplitVowels`（U+0F73・U+0F75・U+0F81）を含まない文字の並びの NFD は、全体を分解してから結合文字を並べ替えたもの
    （UAX #15 の規則）と同じ
  - `strNormalize_idem`: NFD・NFKD は2回しても同じ（`ucSplitVowels`、NFKD は `ucSplitVowelsK` の U+0F77・U+0F79 も含まない文字列）
  - `nfd_twice_ne`: 含むと2回目で変わる例（CRuby・Spinel と同じ結果。tests/programs/unicode_normalize_twice.rb）
  - `ucReorder_perm`・`ucReorder_idem`: 並べ替えは文字を足したり落としたりせず、もう一度しても変わらない
  - `strGraphemes_flatten`・`ucGraphemes_ne_nil`: 書記素をつなぐと元の文字列で、どの書記素も空でない
- `Specs/TextKey.lean`: `text_key_call`・`same_text_call`（見出しは NFKD、`same_text?` は見出しが同じときだけ true）、`same_text_key`
  （`same_text?(s, text_key(s))` は true）、全体の出力 `program_output`

表についての事実（分解の表の値はもう分解されない、など）は、番号の集合を1つの自然数のビットの並びにして `decide +kernel` で確かめる。

## 主張の変更

なし。

## 意味論の範囲

`unicode_normalize`・`unicode_normalize!`・`unicode_normalized?` と、ASCII でない文字列の `grapheme_clusters`・`each_grapheme_cluster`。
ASCII だけの文字列に正しくない形を渡すものと、String を書き換えるプログラムで ASCII だけの文字列の `unicode_normalize` の結果をしまうものは
意味論の対象外（US-ASCII と UTF-8 を区別しないため）。

## 信頼する基盤

`lean/SpinelSem/UnicodeNormData.lean` は `harness/unicode_norm_tables.rb` が CRuby 4.0.4 から作った表で、意味論の一部。正しさの根拠は、
`make check` の `unicode-norm-tables`（CRuby との照合）、`utf8-check`（表の文字を全部通す）、`unicode-norm-check`（乱数の文字列）。
