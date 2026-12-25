# 小さな書き方と、組み込みのクラスの演算子の置き換えを読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-plain-forms.md](../../decisions/2026-12-25-plain-forms.md)。

## 補題と定理

`lean/SpinelSem/Specs/SharedRate.lean`（`tests/programs/shared_rate.rb`）。公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

- `program_output`: ファイル全体の出力
- `discounted_call`: どの値から呼んでも、呼んだときの `rate` で割り引いた値段を返す。割引率は 0 から 100 まで、値段は 0 以上で、Spinel モードでは
  値段と、値段と割引率の積が int64 に収まることが前提
- `priceAt_bounds`: 割引後の値段は 0 以上、もとの値段以下
- `raise_rate_call`: `rate` に足す。Spinel モードでは和が int64 に収まることが前提
- `raise_then_discounted`: `raise_rate(n)` の後の `discounted(yen)` は、上げた後の率で割り引く

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。トップレベルの `define_method`・`public def`、組み込みのクラスの `!`・`=~`・`attr_*`、先に呼んだ後で置き換える組み込みの
メソッドなどを、書き換えて読めるようになった。

## 信頼する基盤

- `harness/source_rewrite_plain_forms.rb`: 書き換えの前後が同じに動くこと。とくに、次を文面から正しく決めること
  - `define_method` のブロックが見る外側の変数が、ファイルのどこでも同じ1つの変数であること
  - 組み込みの値の `@x` に、だれも値を入れないこと
  - `RubyVM::YJIT` への指示と、`Object.send(:remove_const, :NilClass)` などが、プログラムの結果を変えないこと
- `harness/source_rewrite_core.rb`: 置き換えが済んだかを覚える変数を、置き換える場所で正しく変えること
- `harness/source_rewrite.rb`: トップレベルのメソッドの self がいつも main だと言えるときだけ、`@x` をグローバル変数にすること

確かめているのは `harness/plain_form_check.rb`（`make check` の `plain-form-check`）と `harness/source_rewrite_check.rb`。
