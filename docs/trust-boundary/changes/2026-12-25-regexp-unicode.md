# ASCII でない文字の正規表現と、Onigmo の書き方の残り（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-regexp-unicode.md](../../decisions/2026-12-25-regexp-unicode.md)。

## 補題と定理

`lean/SpinelSem/RegexUnicodeLemmas.lean`:

- `ReProg.okOn_of_ascii`: ASCII だけの文字列は、どの正規表現とも照合できる（前と同じ範囲を含む）
- `ReProg.okOn_of_plain`: `i` も `\X` もない正規表現は、どの文字列とも照合できる
- `reNameCap_get`: `reNameCap` が返す番号の組の名前は、探した名前
- `reNameCap_unmatched`: `reNameCap` が返した番号の組が当たっていなければ、その名前の組はどれも当たっていない

`lean/SpinelSem/Specs/RegexpUnicodeSpecs.lean`: `tests/programs/regexp_unicode_specs.rb` の全体の出力。

## 主張の変更

なし。

## 意味論の範囲

`RegexOps.lean` と `Eval.lean` の正規表現の節が、ASCII でない文字、文字クラスの演算、所有的な繰り返し、同じ名前の組などに広がった。
前に値を出していた形の値は変えていない。番号の付く組が 32 個以上の正規表現は、固定した Spinel が断るので、意味論の対象外にした。
文字クラスの中の `[^…]` に否定の項目がある形（`ReItem.hasNeg`）も、CRuby の答えが集合の計算と合わないことがあるので読まない。

## 信頼する基盤

- `lean/SpinelSem/UnicodeCtypeData.lean`: 固定した CRuby から作った文字の種類の表。`make check` の `unicode-ctype-tables` が作り直して照合する
- `i` を付けた照合で、ASCII でない大文字・小文字の組が答えを変えない条件（`reFoldsToAscii`・`ReNode.caseKind`）。CRuby で総当たりして確かめた
- `harness/ast.rb` の `regexp_lit` と `harness/ast_regexp.rb` は、正しい UTF-8 の中身と `u` オプションをそのまま渡す
