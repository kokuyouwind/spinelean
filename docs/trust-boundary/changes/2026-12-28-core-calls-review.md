# 組み込みのクラスのメソッドと開き直しの書き換えの見直し（2026-12-28）

決定の記録は [docs/decisions/2026-12-28-core-calls-review.md](../../decisions/2026-12-28-core-calls-review.md)。

## 補題と定理

足していない。定理の対象の Ruby ファイルの生成物も変わらない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。CRuby と違う値になっていた形を直し、同じ値になると言えない形は読まないか、対象外で止めるようにした。

## 信頼する基盤

段は足していない。信頼する判定のうち、次が変わった。

- NoMethodError・NameError の文面の受け手の書き方を `Pass#described` にまとめた。main のときの直しは `MainSelfPass#name_main`
- クラスの木の答えを文面に書くのは、その名前を Array・Module・Object などで定義し直していないときだけ（`ClassTreePass#core_redefined?`・`made_by_name?`）
- 組み込みが中で呼ぶ名前（`IMPLICIT_CALLERS`）を、測っていないクラス（Class・Method など）に足したときは、Object の行のとおりに呼ばれるとみなす（`MEASURED`）
- `Regexp.linear_time?` の規則（`__sr_linear_text`）。CRuby とランダムに比べて確かめた範囲だけに答え、ほかは対象外で止める
- モジュールのメソッドの中の、引数も括弧もない名前。入れたクラスのどれかが持たなければ `harness/ast.rb` は読まず（`module_lacked_names`）、`BareCallPass#in_includer` が、
  持つかを調べてから呼ぶ形に書き換える

確かめているのは `harness/core_call_check.rb`・`harness/core_reopen_check.rb`・`harness/core_base_check.rb`・`harness/changed_programs.rb`。
