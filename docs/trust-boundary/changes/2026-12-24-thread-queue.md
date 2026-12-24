# `Queue` でつないだ `Thread` を読む（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-thread-queue.md](../../decisions/2026-12-24-thread-queue.md)。1段目は [2026-12-24-thread.md](2026-12-24-thread.md)。

## 補題と定理

`lean/SpinelSem/Specs/ThreadRelay.lean`（`tests/programs/thread_relay.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `relay_run`: 2つの `Queue` と2本のスレッドでつないだ `relay(a, b)` は、どんな Integer でも `[a, b, :done]` を返す。値が積んだ順に、抜けずに届くことを表す。両モード。
- `relay_quiet`: 出力はしない。
- `ready_ok`: 上の2つが始まる状態は、トップレベルを `relay` の定義まで例外なく動かした状態。
- `program_output`: ファイル全体の出力。

前提は、呼び出しの深さとくり返しの上限が 20 以上であること。

**定理が述べているのは、取り出すスレッドを必要になるまで動かさない、書き換えた後の1本のプログラムについて。**
元のファイルがどの順に切り替わっても同じ結果になることは、Lean では示していない。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。独立なスレッドが、次の2つをしてよくなった。

- 1本が積み、1本が待つ `pop` で取り出す `Queue` を使う
- ほかのスレッドが使わず、main も待ち終わってから見る配列・Hash に書き込む

作ったスレッドが1本でも待ち終わっていないうちに、main がその入れ物や `Queue` の `size`・`length`・`empty?`・`closed?` を見ると、対象外で止まる。

## 信頼する基盤

- `harness/source_rewrite_thread_queues.rb`: `Queue` を使う呼び出しを全部見つけること、積む側と取り出す側が1本ずつだと決めること、
  1本だけが書き込む入れ物だと決めること、取り出すスレッドを後で動かすこと

確かめているのは `harness/thread_check.rb`。何度動かしても同じことは、どの順でも同じことの証明ではない。
