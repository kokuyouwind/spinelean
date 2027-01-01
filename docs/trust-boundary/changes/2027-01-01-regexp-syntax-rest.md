# 正規表現の読めない書き方を減らす（2027-01-01）

決定の記録は [docs/decisions/2027-01-01-regexp-syntax-rest.md](../../decisions/2027-01-01-regexp-syntax-rest.md)。

## 補題と定理

`RegexSyntaxLemmas.lean` に足した。

| 定理 | 内容 |
| --- | --- |
| **`reCompile_of_badMsg`** | RegexpError の文がある正規表現は、読めない（照合できる正規表現を例外にしない） |
| `reM_cond_set`・`reM_cond_unset` | `(?(g)a\|b)` は、組 g が当たっていれば a、いなければ b |
| `reM_gpos` | `\G` は、探し始めた位置だけで当たる |
| `ReProg.keepFix_of_plain`・`ReProg.keepMoves_of_plain` | `\K` を含まない正規表現は、当たった場所を変えず、`=~` も止まらない |

## 主張の変更

変えていない。`RegexLookaroundLemmas.lean` の2つの補題は、証明の `decide` を `decide +kernel` にした（使う公理は増えない）。

## 意味論の範囲

- `RegexOps.lean`: 読み方と照合を広げた。新しく読む書き方、CRuby の誤りと見られるので止める形、正しくない正規表現の例外の文は、決定の記録にある
- `Eval.lean` は3行を変えた。`reLit`（正しくない正規表現を RegexpError にする）、`"%tilde"`（`\K` が始まりを動かしたら対象外で止める）、
  `regexpMethods` の `"%tilde"`（左が正規表現のときも同じ行を通す）
- テストプログラム: `tests/programs/regexp_syntax_rest.rb`

## 信頼する基盤

- `lean/SpinelSem/UnicodeCtypeData.lean` の表に、スクリプト・一般カテゴリ・絵文字などの集まりを足した。固定した CRuby から作る。表にする名前と、CRuby には
  あるが表にしない名前は `harness/unicode_property_names.txt`
- `harness/ast_regexp.rb`: 動かすときに作る正規表現があり、`rescue` を書いていて、RegexpError のクラスがないファイルは、そのまま読まない
- `harness/source_rewrite_small_calls.rb` の `CoreErrorPass`: そのようなファイルに `class RegexpError < StandardError; end` を足す
- `harness/coverage.rb` の `SPEC_DIFF` に `regexp_class_open_bracket.rb` を足した

確かめているのは `harness/regexp_syntax_check.rb`・`harness/regexp_check.rb`・`harness/unicode_ctype_tables.rb`。
