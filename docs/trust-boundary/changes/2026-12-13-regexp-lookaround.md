# 正規表現の先読み・後読み・後方参照・`x` オプションと、`$~` を読むスコープの `sub`・`gsub`・`scan`

docs/decisions/2026-12-13-regexp-lookaround.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`reM_ahead_pos_ok`** | 肯定の先読みは文字を読み進めない: 中身が当たったら、続きをいまの位置で中の組とともに呼ぶ（RegexLookaroundLemmas.lean） |
| **`reM_ahead_neg_fail`・`reM_ahead_neg_ok`** | 否定の先読みは、中身が当たらなければ続きをいまの位置で組を変えずに呼び、当たれば当たらない |
| **`reM_behind_pos_ok`・`reM_behind_pos_short`・`reM_behind_neg_short`** | 肯定の後読みは当たっても読み進めない。枝の長さがいまの位置より長ければ、肯定は当たらず否定は続きを呼ぶ |
| **`reM_bref_unset`** | 当たっていない組への後方参照は当たらない |
| **`reParse_bref_out_of_range`・`reParse_exact_opt_empty`** | 組の数より大きい番号の後方参照は読まない。`/a{2}?/` は空の文字列に当たる |
| **Specs/RegexpLookaroundSpecs.lean** | tests/programs/regexp_lookaround_specs.rb（先読みで書いた `commify` と後方参照で書いた `doubled_word`）の全体の出力 |

## 主張の変更

変えていない。

## 意味論の範囲

`ReNode` に先読み（`ahead`）・後読みの枝（`behind`）・後方参照（`bref`）を足し、`x` オプション（読み取りで空白とコメントを飛ばす）、
`Regexp#inspect`・`to_s`・`options` の `x` を足した。`{n}?` を「`{n}` を0回か1回」に読み直した（これまでは最短一致に読んでいた。
Onigmo の Ruby の構文と違っていた）。`$~` を読むスコープで、ブロックのない `sub`・`gsub`・`sub!`・`gsub!`・`scan`（パターンは
Regexp、置き換えは String）を読み、`$~` に残す MatchData を内部のメソッド `%sub_md`・`%gsub_md`・`%scan_md` で求める。

## 信頼する基盤

`harness/ast.rb` が正規表現のリテラルの `x` を読む（オプションの数に 2 を足す）ようにし、`$~` を読むスコープのブロックのない
`sub`・`gsub`・`sub!`・`gsub!`・`scan` を、受け手と引数を一度ずつ評価して `$~ = 受け手.%sub_md(…)` のあとにもとの呼び出しをする形に
読む `re_last_call` を足した。
