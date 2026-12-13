# 正規表現の続き（名前つきの組・`s[re]`・`rindex`・`partition`・`split` の limit・`gsub` のブロックと Hash）

docs/decisions/2026-12-13-regexp-more.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`reSearchBack_rightmost`** | 後ろから探すと右端の当たり: 返した当たりの始まりより右で探し始めまでのどの位置から始めても当たらない（RegexMoreLemmas.lean） |
| **`reSearchBack_none`** | 後ろから探して当たらなければ、探し始めから左のどの位置から始めても当たらない |
| **`reSplitN_one`** | limit が 1 の `split` は全体（空の文字列なら空の配列） |
| **`reGsubPieces_nil`** | 当たりがなければ、置き換えの組み立ては元の文字列 |
| **`reNameIdx_get`** | 名前つきの組の番号は名前の並びの位置を指す |
| **`reGsubBlkO_congr`・`reGsubBlkO_eventually`** | 正規表現の `gsub`・`sub` のブロックの評価が fuel を増やしても変わらない（DenoteProof.lean。評価器と翻訳の一致に使う） |
| **Specs/RegexpMoreSpecs.lean** | tests/programs/regexp_more_specs.rb（名前つきの組の `=~` で書いた `version_of` と limit つきの `split`）の全体の出力 |

## 主張の変更

凍結した定理の主張は変えていない。凍結していない `dispatchO_str`（Eval.lean）と `dispatch_str`・`dispatch_of_noObj`（RubyMLemmas.lean）に、Hash で置き換える `sub`・`gsub` でないという前提
`reHashArgs f vs = false`（自動で `simp` が示す）を足した。ほかの既存の証明の直しは、場合分けの数を合わせただけ（SpecSupport.lean）。

## 意味論の範囲

名前つきの組（RegexOps.lean の読み取り、MatchData の名前の引数・`names`・`named_captures`・`inspect`）、置き換えの `\k<名前>`・`\+`、
`s[re]`・`slice(re)`・`rindex(re)`・`partition(re)`・`rpartition(re)`・limit つきの `split`、正規表現の `gsub`・`sub` のブロック、
Hash で置き換える `gsub`・`sub`・`gsub!`・`sub!`、正規表現の `split`・組のない `scan` のブロック、`Symbol#match?(str)`、`m[i, len]`。
テストプログラム tests/programs/regexp_more.rb・regexp_more_specs.rb（定理の対象）と Spinel の誤りの回帰
（regexp_slice_neg_spinel_bugs.rb・gsub_hash_default_spinel_bugs.rb）、ランダムな差分テスト harness/regexp_check.rb に名前つきの組と
新しいメソッドを足した。

## 信頼する基盤

`harness/ast.rb` に、`/(?<x>…)/ =~ s`（MatchWriteNode）を `$~` と名前の変数の代入に読む `match_write` と、`sub`・`gsub`・`sub!`・`gsub!`
の最後の括弧のない Hash（KeywordHashNode）を Hash リテラルに読む決まり（`HASH_LAST_ARG`）を足した。
