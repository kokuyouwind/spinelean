# 定数に渡すブロックと、値にしたクラスの new を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-constant-blocks.md](../../decisions/2026-12-25-constant-blocks.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。`Kernel.proc { … }`、変数に入れた親の `Class.new(k) { … }`、`initialize` がブロックを受け取るクラスを値にした `k.new`、
既定値のブロックを持つ Hash の `to_proc` と `&h` を、書き換えて読めるようになった。

## 信頼する基盤

- `harness/source_rewrite_constant_blocks.rb`: 変数に入っている定数を、文面から正しく決めること。使わない `Class.new(…) { … }` を消しても、
  プログラムの結果が変わらないこと
- `harness/source_rewrite_forms.rb`: `k.new` が動くときに、比べる相手のクラスがもうあること
- `harness/source_rewrite_dispatch.rb`: 既定値のブロックを持つ Hash の `to_proc` が、`h[k]` と同じ値を返すこと
- `harness/source_rewrite_core.rb`: `x.public_send(m)` の `m` が足した名前なら、必ず対象外で止まること
- `harness/source_rewrite_shown_forms.rb`: 後の引数が前の引数の値を変えないと決めた `puts a, b` では、本当に変えないこと
- `guard_messages`（`harness/source_rewrite.rb`）: 書き換えが足したクラスの名前が例外の文に出るところで、必ず対象外で止まること

確かめているのは `harness/constant_block_check.rb`（`make check` の `constant-block-check`）、`harness/rewrite_mix_check.rb`（見つけた誤りは `harness/rewrite_found.rb`）、 `harness/source_rewrite_check.rb`。
