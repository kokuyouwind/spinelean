# 段階 U4: ASCII でない文字の大文字・小文字、casecmp?、inspect と dump

docs/decisions/2026-12-18-utf8-case-inspect.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `uc_ascii_of_lt`・`uc_ascii` | `UnicodeCaseLemmas.lean`。ASCII の文字では、Unicode の表の写し（`ucUpper`・`ucLower`・`ucTitle`・`ucSwap`・`ucFold`）が ASCII の写し（`Char.toUpper`・`Char.toLower`・`swapCaseChar`）の1文字と同じ（128 文字を `decide +kernel`） |
| **`evalSend_upcase_utf8`**・**`evalSend_downcase_utf8`**・**`evalSend_str_capitalize_utf8`**・**`evalSend_str_swapcase_utf8`** | `upcase` などは、ASCII かどうかによらず表の写しを1文字ずつつないだもの（`capitalize` は先頭をタイトルケース） |
| **`evalSend_str_casecmpP_utf8`** | `casecmp?` は両方を `downcase(:fold)` の表で畳み込んで比べたもの |
| `evalSend_str_dump_utf8` | ASCII でない文字列の `dump` も `strDump`（ASCII でない文字は `\u`） |

## 主張の変更

凍結した主張は変えていない。弱めた主張はない。ASCII の前提つきの `evalSend_upcase`・`evalSend_downcase`・`evalSend_str_capitalize`・
`evalSend_str_dump` は、`*_utf8` と同じ値を ASCII の写しで書いたものとして残した（評価器の ASCII の枝は変えていない）。

## 意味論の範囲

- `upcase`・`downcase`・`capitalize`・`swapcase`（String・Symbol）と `upcase!`・`downcase!`・`capitalize!`・`swapcase!` は、ASCII でない
  文字を含んでもよい。CRuby 4.0.4（Unicode 17.0.0）の1文字ずつの写しの表（`UnicodeData.lean`、生成物）を使う
- `casecmp?` は ASCII でない文字列も比べる（Unicode の畳み込み）
- `inspect`（`p`・配列・Hash の表示も）は ASCII でない文字を含んでもよい。UTF-8 のロケールを前提にし、表示できる文字はそのまま、
  ほかは `\uXXXX`・`\u{XXXXX}`。`dump` は ASCII でない文字をいつも `\u` にする
- Symbol のリテラルと `inspect` は、ASCII でない文字を英字と同じに扱う（`:日本`・`:é?`。`harness/ast.rb` の `SYMBOL_NAME`）
- 差分テスト: `tests/utf8_probes/case.txt`（手書き 64 式）と `case_all.txt`（`harness/unicode_tables.rb` の生成物 194 式。大文字・小文字の
  どれかを持つ ASCII でない文字を全部通し、`inspect` のそのまま書く範囲の端を通す）を足した。`make utf8-check` は 675 個の式のうち、
  読めない 14、意味論が CRuby と一致 612、意味論の対象外 49、意味論が違う 0（U3 のときは 417 個で一致 331・対象外 67）
- `make check` に `unicode-tables`（生成物が固定した CRuby から作り直したものと同じか。生成器は、表を `UnicodeCaseOps.lean` と同じ
  読み方で全文字読み直して元の写しに戻ることと、文字列の写しが1文字ずつの写しをつないだものであることを乱数の文字列で確かめる）を足した

## 信頼する基盤

`harness/ast.rb` が Symbol のリテラルの名前に ASCII でない文字を通すようにした（読み方は変えていない）。Unicode の表は意味論の定義の
一部（生成物）で、その正しさは `unicode-tables` と差分テストで支える。意味論の `inspect` は UTF-8 のロケールの CRuby を写す。
