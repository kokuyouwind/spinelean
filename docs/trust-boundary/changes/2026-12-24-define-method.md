# 名前が文面から決まる `define_method`（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-define-method.md](../../decisions/2026-12-24-define-method.md)。

## 補題と定理

`lean/SpinelSem/Specs/UnitMethods.lean`（`tests/programs/unit_methods.rb`）:

- `feet_to_inches`・`yards_to_inches`: `each` の中の `define_method` が作る2つのメソッドは、それぞれ `n * 12`・`n * 36` を返す。Spinel モードでは積が int64 に収まること
- `yards_eq_three_feet`: `n` ヤードと `3 * n` フィートは、同じ長さになる
- `program_output`: ファイル全体の出力

公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。

## 意味論の範囲

変更なし（`Eval.lean` は同じ）。

## 信頼する基盤

読む前の書き換えに `DefineMethodPass`（`harness/source_rewrite_define_method.rb`）が加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- `define_method` に渡したブロックを、同じ引数の `def` にすること
- クラスの本体の `each` と、クラスの関数の呼び出しを、その場に並べること。どの関数が呼ばれるかと、メソッドの名前を文面から決めること
- ブロックが覚えた変数を、並べた場所ごとのグローバル変数にすること

`OperatorPass` は、演算子を引数1つでない形（`a.==(b, 2)`）で呼ぶファイルを書き換えなくなった。

確かめているのは `harness/define_method_check.rb` と `harness/source_rewrite_check.rb`。
