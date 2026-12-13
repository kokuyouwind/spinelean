# 正規表現の中に書くオプションと、`$~` を読むスコープの `index`・`rindex`

docs/decisions/2026-12-14-regexp-inline-options.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`reM_opt`・`reM_opt_none`** | `(?imx-imx:…)` の木 `opt` は中身だけを書いたオプションで照合し、続きはそのまま渡す。何も変えない `opt` は中身と同じ（RegexInlineOptionLemmas.lean） |
| **`reParse_inline_icase_alt_hit`・`reParse_inline_icase_alt_miss`** | `/a(?i)b\|c/` は `a(?i:b\|c)`: `"aC"` に当たり `"C"` に当たらない |
| **`reParse_inline_icase_off_hit`・`reParse_inline_icase_off_miss`** | `/a(?-i:b)/i` は `"Ab"` に当たり `"AB"` に当たらない |
| **`reParse_inline_unknown_flag`** | `imx` でないオプションの文字（`(?a)`）は読まない |
| **Specs/RegexpInlineOptionsSpecs.lean** | tests/programs/regexp_inline_options_specs.rb（`(?i:…)`・`(?i)` で書いた `note_body`・`image?`）の全体の出力 |

## 主張の変更

変えていない。

## 意味論の範囲

`ReNode` に中に書くオプション（`opt`）を足し、`(?imx-imx)`・`(?imx-imx:…)` を読む（`x` は読み取りだけ）。`Regexp#to_s` が、
中身の頭の `(?imx-imx)` と全体を囲む `(?imx-imx:…)` をオプションに入れて外すようにした（CRuby の `rb_reg_str_with_term`。
これまでは `(?:…)` だけを外していた）。`$~` を読むスコープで、最初の引数が正規表現のリテラルの `index`・`rindex` を読み、
`$~` に残す MatchData を内部のメソッド `%index_md`・`%rindex_md` で求める。

## 信頼する基盤

`harness/ast.rb` の `re_last_call` が、`$~` を読むスコープの `index(re)`・`index(re, pos)`・`rindex(re)`・`rindex(re, pos)`
（最初の引数が正規表現のリテラルのもの）も、受け手と引数を一度ずつ評価して `$~ = 受け手.%index_md(…)` のあとにもとの呼び出しを
する形に読むようにした。
