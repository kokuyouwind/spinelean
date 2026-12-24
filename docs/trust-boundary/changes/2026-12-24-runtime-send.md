# 名前が実行時に決まる `send` と、値としての `Symbol#to_proc` を読む（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-runtime-send.md](../../decisions/2026-12-24-runtime-send.md)。

## 補題と定理

`lean/SpinelSem/Specs/MoveCounter.lean`（`tests/programs/move_counter.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `move_send`: `def move(counter, way, k) = counter.send(way, k)` は、`way` が `:up` か `"up"` なら `@n + k`、`:down` か `"down"` なら
  `@n - k` を返す。状態は変えない。前提は、Spinel モードで結果が int64 に収まること（`Fits`）。
- `move_back`: 上げてから同じだけ下げた数は、元の数と同じ（モデルについての定理）。
- `up_call`・`down_call`: 呼ばれるメソッドの結果。
- `program_output`: ファイル全体の出力。

`move_send` が述べているのは、名前ごとの呼び出しに書き換えた後のメソッドについて。元の `send` と同じに動くことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、名前が実行時に決まる `send`・`__send__`・`public_send` と、値としての `Symbol#to_proc` に広がった。
候補にない名前で呼ぶと、元の `send` のまま動く。意味論がその形を読めなければ対象外になる。

## 信頼する基盤

Ruby ソースから意味論の AST への変換に、次が加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- `harness/source_rewrite_send.rb`: 名前の候補を集めることと、名前ごとの直接の呼び出しにすること。見えないメソッド（private など）を候補から外すこと
- `harness/ast.rb` の `guarded_arm`: 読めない枝を、そこに来たときだけ対象外で止まる式にすること

確かめているのは `harness/runtime_send_check.rb` と `harness/source_rewrite_check.rb`。
