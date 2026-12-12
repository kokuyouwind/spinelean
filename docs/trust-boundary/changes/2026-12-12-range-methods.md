# Integer の Range のメソッドの続き

docs/decisions/2026-12-12-range-methods.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`evalSend_range_eql`・`evalSend_range_count_int`・`evalSend_range_overlap`** | `eql?`・`count(k)`・`overlap?` の評価（RangeMoreLemmas.lean） |
| **`rangeOverlapInt_excl`** | `(a...b).overlap?(c...d)` は `a < b ∧ c < d ∧ a < d ∧ c < b` と同じ |
| **Specs/RangeMethods.lean** | tests/programs/range_methods.rb の全体の出力と、`clash?`・`hits`・`same_span?` の仕様、`clash?` の条件が「共通の整数がある」と同じこと（`clash_iff`） |

## 主張の変更

変えていない。`enumPredM` のパターンの場合を `enumPatCallE` にしたので、それを開く証明（BuiltinEnumLemmas・PredIndexLemmas・
RangeHashFindLemmas・ArrFindLemmas・EnumrTwoPredLemmas・EnumrOnePredUniqLemmas）の `simp` に `enumPatCallE` を足した（証明だけ）。

## 意味論の範囲

Integer の Range の `eql?`・`count(v)`・`overlap?`・`drop`・`one?`・`grep`・`grep_v`・`bsearch`・幅を省いたブロックつきの `step`、
Enumerable の `all?`・`any?`・`none?`・`one?` のパターンの引数、`Integer#===`。
テストプログラム tests/programs/range_methods.rb（定理の対象）と、Spinel との差の回帰 range_bsearch_mid_spinel_bugs.rb・
range_step_noarg_spinel_bugs.rb、ランダムな差分テスト harness/range_more_check.rb（make check の range-more-check）。

## 信頼する基盤

`harness/ast.rb` の `SENDS` に `overlap?`、`BUILTIN_ENUM_SENDS` に `one?`・`grep`・`grep_v` を足した。
