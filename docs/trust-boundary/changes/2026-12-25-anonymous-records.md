# 名前のない Struct と Data を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-anonymous-records.md](../../decisions/2026-12-25-anonymous-records.md)。

## 補題と定理

`lean/SpinelSem/Specs/AnonymousSpan.lean`（`tests/programs/anonymous_span.rb`）。公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

- `program_output`: 全体の出力
- `ordered_call`: `ordered(a, b)` は、`low` が小さいほう、`high` が大きいほうの新しい Struct を返し、ほかは何も変えない
- `width_call`: `width(a, b)` は、大きいほうから小さいほうを引いた数を返す。Spinel モードでは差が int64 に収まることが前提
- `width_comm`・`width_nonneg`: その数は引数の順によらず、負にならない

## 主張の変更

凍結した主張は変更なし。`Specs/SpanRecord.lean` のメソッド表 `methods` に、書き換えが足す関数 `__sr_struct_texts` を加えた。
定理の文面は同じ。

## 意味論の範囲

`Eval.lean` は変更なし。トップレベルの定数とクラスの親のほかに書いた `Struct.new`・`Data.define` と、文面から計算できるメンバーの並びを読めるようになった。

## 信頼する基盤

- `harness/source_rewrite_anonymous_records.rb`: 何度も通る場所の `Struct.new` を1つのクラスにしても、違いが見えないと文面から正しく決めること
- `harness/source_rewrite_class_new.rb`: 名前のないクラスの名前が見えうる所を、全部拾うこと
- `harness/source_rewrite_record_members.rb`: 代入の後で中身を変えていない配列と Hash を、文面から正しく決めること

確かめているのは `harness/anonymous_record_check.rb`（`make check` の `anonymous-record-check`）と `source-rewrite-check`。
