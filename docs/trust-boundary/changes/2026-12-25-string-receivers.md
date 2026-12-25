# 受け手のクラスが文面からわからない String のメソッド（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-string-receivers.md](../../decisions/2026-12-25-string-receivers.md)。

## 補題と定理

`lean/SpinelSem/Specs/WithUnit.lean`（`tests/programs/with_unit.rb`）:

- `program_output`: ファイル全体の出力（どちらのモードでも同じ）
- `with_unit_int`: 数を渡すと新しい `"12px"` を返し、前からあったオブジェクトは変えない
- `with_unit_string`: String を渡すと、その String 自身に `"px"` を足して返す

公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。`fiber_interleave.rb`・`fresh_strings.rb` は一部の読み方が変わったので、全体の出力の定理が指すプログラムも変わる。出力は同じ。

## 意味論の範囲

`Eval.lean` は変更なし。前提も増えていない。`"abc".frozen?` の Spinel モードの答えを false から true に直した。

## 信頼する基盤

- `harness/fresh_strings.rb` の `LOOSE`・`TEXTS`: 新しい String を返すクラスとメソッドの組
- `harness/string_flow.rb` の `literal?`: 値がまだ書き換えていないリテラルかを見分けること
- `harness/library_sources/lazy.rb` の `size`・`zip`

確かめているのは `harness/string_identity_check.rb` と `harness/small_forms_check.rb`。
