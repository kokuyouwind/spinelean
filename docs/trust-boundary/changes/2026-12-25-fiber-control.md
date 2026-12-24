# `Fiber.current`・storage・`transfer`・`Fiber#raise`・`kill` と、メソッドの中の `Fiber.yield` を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-fiber-control.md](../../decisions/2026-12-25-fiber-control.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、`Fiber` の `resume`・`alive?` のほかのメソッドと、本体から呼ぶメソッドの中の `Fiber.yield` に広がった。

## 信頼する基盤

Ruby ソースから意味論の AST への変換に、次が加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- `harness/source_rewrite_fiber_control.rb`: 代わりのクラス `Fiber` の `transfer`・`raise`・`kill`・`storage` などと、どの Fiber に戻るか
- `harness/source_rewrite_fiber_inline.rb`: 呼び先が文面から1つに決まる呼び出しを見つけて、メソッドの本体に置き換えること
- `harness/source_rewrite_fibers.rb`: くり返しのブロックの変数を後まで覚えるブロックに、1回ごとの値を写すこと

確かめているのは `harness/fiber_check.rb`（`--control` も）と `harness/source_rewrite_check.rb`。
