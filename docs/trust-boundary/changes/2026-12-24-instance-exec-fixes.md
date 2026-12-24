# instance_exec と Method の値の、CRuby と違った読み方を直す（2026-12-24）

[docs/decisions/2026-12-24-instance-exec-fixes.md](../../decisions/2026-12-24-instance-exec-fixes.md)

## 主張の変更

変えていない。`lean/` は無変更。

## 信頼する基盤

読み方と書き換えの誤りを直した（表は決定の記録にある）。

- `harness/ast_block_pass.rb`: 中身のわからない Proc に渡す値の数を、Enumerator のもとの受け手も見て決める。書き換えが置いた `bind_call` だけを `K#f` の呼び出しに読む
- `harness/ast_instance_exec.rb`: 引数と `&k` の評価の順。環境の self と区別できない nil への `instance_exec` を止める
- `harness/source_rewrite_methods.rb`・`source_rewrite_dispatch.rb`: `m.[] { … }` のブロックと、クラスの値の `method(:f)` を持つクラスの確かめ方
