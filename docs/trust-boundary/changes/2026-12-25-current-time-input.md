# いまの時刻を、外から渡す入力として読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-current-time-input.md](../../decisions/2026-12-25-current-time-input.md)。

## 補題と定理

`lean/SpinelSem/Specs/ClockMonthEnd.lean`（`tests/programs/clock_month_end.rb`）。公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

| 定理 | 内容 |
| --- | --- |
| `program_output` | 引数なしで起動したときの、ファイル全体の出力 |
| **`program_output_input`** | 時差 0 の環境で、2028年の各月の最後のナノ秒のどれで動かしても、出す日はその月の最後の日である |

## 主張の変更

なし。`ProgramInput` に、既定値が空の欄 `clock` を足した。いまある `programWith` は `clock` を読まない。

## 意味論の範囲

`Eval.lean` は変更なし。`Time.now`・引数のない `Time.new`・`Process.clock_gettime` を読めるようになった。

## 信頼する基盤

- 時計を読むたびに列の先頭を1つ取り出すこと。**時計が戻らないことは仮定しない**
- `harness/source_rewrite_clock.rb` の単位の直し方と、時計の値がナノ秒の整数で表せること
- ローカル時間の `Time.now` は、時差がプログラムの間ずっと同じという前提（[2026-12-25-time-zone-input.md](2026-12-25-time-zone-input.md)）も使う

確かめているのは `harness/clock_value_check.rb`（`make check` の `clock-value-check`）と `tests/programs/clock_readings.rb`。前者は CRuby だけ。
`harness/source_rewrite_check.rb` は、時計を読むファイルでは、書き換える前のプログラムが読んだ時刻を記録して、書き換えた後に渡す
（代わりの Thread は実際には待たないので、本物の時計では経った時間が変わる）。
