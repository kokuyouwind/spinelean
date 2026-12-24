# 標準出力と標準エラー出力を値として読む（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-standard-streams.md](../../decisions/2026-12-24-standard-streams.md)。

## 補題と定理

`lean/SpinelSem/Specs/OutputPort.lean`（`tests/programs/output_port.rb`）の `program_output`: ファイル全体の出力。
公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。`$stdout`・`STDOUT`・`$stderr`・`STDERR` を値として使う形、`$stdout`・`$stderr` を差し替える形、`warn`・`putc`・`display`、
差し替えていない `$/`・`$,`・`$;` を読めるようになった。

意味論の結果に標準エラー出力はない。定理は、標準エラー出力に何を書いたかについて何も言わない。

## 信頼する基盤

- `harness/source_rewrite_streams.rb`: 出力のメソッドを呼ぶ所と、`$stdout` を差し替える所を、文面から全部見つけること
- `harness/library_sources/stdio.rb`: 代わりのクラスが、差し替えた先の `write` などを CRuby と同じ回数・同じ引数で呼ぶこと

確かめているのは `harness/stream_check.rb`（`make check` の `stream-check`）と `harness/source_rewrite_check.rb`。
後者は、標準エラー出力の内容を例外の行だけ比べる。
