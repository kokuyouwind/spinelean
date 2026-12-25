# Time を継承したクラスと、値として渡す Time を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-time-classes.md](../../decisions/2026-12-25-time-classes.md)。

## 補題と定理

`lean/SpinelSem/Specs/TimeDeadline.lean`（`tests/programs/time_deadline.rb`）。公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

| 定理 | 内容 |
| --- | --- |
| `program_output` | ファイル全体の出力 |
| **`end_of_checked`** | 2024年の6つの月（12月を含む）と、2023年・2000年・2100年の2月で、`Deadline.end_of` は月の最後の日の 59 秒を指す `Deadline` を返す。環境の時差が何でも成り立つ |

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。`class C < Time`、値として渡す Time、`class Time` に足したクラスメソッドを読めるようになった。

## 信頼する基盤

- `harness/source_rewrite_time_classes.rb` の書き換え（`Time` をどこでも代わりのクラスにすること、名前を元に戻すところ、`initialize` を分けること）
- 代わりのクラスの中身は `harness/library_sources/time.rb` のまま

確かめているのは `harness/time_class_check.rb`（`make check` の `time-class-check`）と `tests/programs/time_classes.rb`。
`harness/source_rewrite_core.rb` の、Object に足したメソッドと Comparable・Enumerable の順の直しは、`tests/programs/comparable_before_object.rb` で確かめている。
