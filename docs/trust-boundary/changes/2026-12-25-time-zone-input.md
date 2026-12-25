# 環境の時差を、外から渡す入力として読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-time-zone-input.md](../../decisions/2026-12-25-time-zone-input.md)。

## 補題と定理

`lean/SpinelSem/Specs/TimeZoneDays.lean`（`tests/programs/time_zone_days.rb`）。公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

| 定理 | 内容 |
| --- | --- |
| `program_output` | 時差 0 で起動したときの、ファイル全体の出力 |
| `offset_any` | `p Time.at(0).utc_offset` は、任意の時差でその秒数を出す |
| **`program_output_input`** | いま使われている 40 の時差のどれでも、2024年2月28日の長さは 86400 秒と出る |

## 主張の変更

なし。`ProgramInput` に、既定値 0 の欄 `zone` を足した。いまある `programWith` は `zone` を読まない。

## 意味論の範囲

`Eval.lean` は変更なし。ローカル時間の Time の年月日・`to_i`・`utc_offset` などを読めるようになった。時差の名前と、`ENV` を使うファイルの
ローカル時間は、対象外で止まる。

## 信頼する基盤

- **時差はプログラムの間ずっと同じ1つの値、という前提**。夏時間のある地域と、時差を変えたことのある地域では成り立たず、`programWith input` の定理は当てはまらない
- `harness/source_rewrite_time.rb`: ローカル時間の Time を作りうるファイルを見落とさないこと。見落とすと、対象外で止まる（違う値にはならない）
- `lean/SpinelSem/Input.lean` の `zone` と、動かすときの環境変数 `TZ`（`harness/program_input.rb` の `zone_env`）が同じ時差を指すこと

確かめているのは `harness/time_value_check.rb`（`make check` の `time-value-check`）と `tests/programs/time_zone.rb`。
