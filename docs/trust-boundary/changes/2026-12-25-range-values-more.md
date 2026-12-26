# 端が nil かもしれない Range と、文字列の中の語（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-range-values-more.md](../../decisions/2026-12-25-range-values-more.md)。

## 補題と定理

足していない。`Specs/VersionRange.lean` は、読み方が変わった代わりのクラスに合わせて補題 `version_not` を広げた（`Numeric` も加えた）。

## 主張の変更

なし。`version_range.rb` の読み方が変わったので、全体の出力の定理が指すプログラムも変わる。出力は同じ。

## 意味論の範囲

`Eval.lean` は変更なし。前提も増えていない。`method_missing` を持つオブジェクトの `puts` は、違う出力を出していたのを、対象外で止めるようにした。

## 信頼する基盤

- `harness/source_rewrite.rb` の `without_prose`: 空白にした文字列リテラルが、名前にもプログラムにもならないこと
- `harness/source_rewrite_range_values.rb` の端の種類の見分け方と、`__sr_range_at`・`__sr_range_inspect`・`dup`・`clone` の読み替え

検査は `harness/range_value_check.rb` と、読み方が変わったプログラムの前後の比較（`harness/changed_programs.rb`）。

添字の `nil..nil` も、Hash のあるファイルでは書き換えない。後から足したインスタンス変数を読むファイルの `dup`・`clone` は読まない。
自作の Numeric を端にした Range は、自作の `<=>` で比べる（`tests/programs/review_nil_range_keys.rb`）。
