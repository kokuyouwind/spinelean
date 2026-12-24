# 値が文面から決まる Time を、代わりのクラスで読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-time-values.md](../../decisions/2026-12-25-time-values.md)。

## 補題と定理

`lean/SpinelSem/Specs/TimeLastDay.lean`（`tests/programs/time_last_day.rb`）。公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

| 定理 | 内容 |
| --- | --- |
| `program_output` | ファイル全体の出力 |
| **`last_day_rule`** | 時差 `+09:00` の3月1日の1日前を `strftime("%d")` で出すメソッドが、1900・2000・2023・2024・2100年で、うるう年なら 29、ほかは 28 を返す（CRuby モードと Spinel モード） |

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。`strftime`、時差を書いた Time、秒の端数、文字列から作る Time を読めるようになった。環境の時差で値が変わるものは、
動いたところで対象外で止まる。`Time.now` は読まない。

## 信頼する基盤

- `harness/library_sources/time.rb`: 代わりのクラスが CRuby の Time と同じ値を返し、CRuby と Spinel で違う形で止まること
- `harness/source_rewrite_time.rb`: Time を作るところを文面から全部見つけ、代わりのクラスの名前（`Time__sr_v`）が出力に出ないこと

確かめているのは `harness/time_value_check.rb`（`make check` の `time-value-check`）と `harness/source_rewrite_check.rb`。
