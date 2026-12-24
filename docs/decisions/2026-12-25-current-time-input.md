# いまの時刻を、外から渡す入力として読む（2026-12-25）

## 決めたこと

`Time.now` と `Process.clock_gettime` は、いままで読めなかった。時差（[2026-12-25-time-zone-input.md](2026-12-25-time-zone-input.md)）・乱数
（[2026-12-25-random-input.md](2026-12-25-random-input.md)）と同じ形で、時計を読んだ値を外の入力にする。

- `ProgramInput` に `clock : List Nat`（ナノ秒の列、既定は空）を足す。時計を読むプログラムは、最初の文の前で定数 `$%clock` にこの列を置く
- 時計を読むたびに、列の先頭を1つ取り出す。足りなければ対象外で止まる
- `Time.now`・`Time.now(in: …)`・引数のない `Time.new` は、`TimePass` が代わりのクラスの Time にする
- `Process.clock_gettime(Process::CLOCK_MONOTONIC, 単位)` は、書き換え `ClockPass`（`harness/source_rewrite_clock.rb`）が、取り出した値を単位に直す関数にする

`Eval.lean` と、いまある定理の主張は変えていない。

## 時計について仮定しないこと

列は小さい順とは限らない。`Time.now` は時刻合わせで戻ることがあるからである。`Time.now - t0 >= 0` を使う定理は、列が小さい順に並んでいることを
自分の前提（`InputOk`）に書く。

`CLOCK_MONOTONIC` と `CLOCK_REALTIME` も同じ列から取り出す。読んだ順に並べれば、どの時計の読み取りも1つの列で表せるので、これで足りる。
2つの時計の値の間に関係があるとは、どの定理も言わない。

## 比べた案

| 案 | 採らなかった理由 |
| --- | --- |
| 起動した時刻だけを入力にし、プログラムの間は止まっているとする | `Time.now - t0` がいつも 0 になる、本物と違う定理が示せてしまう |
| 時計ごとに別の列にする | 入力が増えるだけで、示せることは変わらない |
| 列を小さい順に限る | `Time.now` では成り立たないことがある。要る定理だけが前提に書けばよい |

## 対象外で止めるもの・読まないもの

- `sleep` で時計が進むこと。`until Time.now > limit; sleep 0.1; end` は、列の値が limit を超えるまで回り、足りなければ対象外で止まる
- 値が実行時に決まる時計の種類と単位、`Process.times`・`Process.clock_getres`

## 確かめたこと

- `harness/clock_value_check.rb`: 時計の値をそのまま出力するプログラムを作り、CRuby が読んだ値を記録して意味論に渡す
- `harness/source_rewrite_check.rb`: 時計を読むファイルでは、書き換える前のプログラムが読んだ時刻を、書き換えた後に渡して比べる。
  読めない `clock_gettime` が1つでもあるファイルは、どれも書き換えない（残りが本物の時計を読んで、列の時刻と食い違う）
- `tests/programs/clock_readings.rb`: 時計の値によらない性質を、Spinel でも見る
- 小数の秒は、どちらでも「ナノ秒の整数 / 10^9」の形の値だった（CRuby と Spinel で 2 万回ずつ）
- 時計を使う Spinel のテスト 131 本で、一致が 7 本増え、減ったものはない

差分テストで列を書いていないときは、少しずつ進む2つの列（`ProgramInput::CLOCK`・`OTHER_CLOCK`）で動かし、出力が同じかを見る。

## 定理

`lean/SpinelSem/Specs/ClockMonthEnd.lean`。`program_output_input`: 時差 0 の環境で、2028年（うるう年）の各月の最後のナノ秒の 12 通りの時刻のどれで動かしても、
`month_end` は同じ月の、今日以後の日で、その翌日は 1 日になる。

時刻を変数のままにしなかったのは、整数の計算のたびに int64 に収まるかを調べるため、値が変数ではカーネルの計算が進まないから。
