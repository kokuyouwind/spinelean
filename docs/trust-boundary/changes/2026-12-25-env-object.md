# ENV への代入・削除と、値として渡した ENV を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-env-object.md](../../decisions/2026-12-25-env-object.md)。

## 補題と定理

`lean/SpinelSem/Specs/EnvDefaults.lean`（`tests/programs/env_defaults.rb`）の `program_output`: ファイル全体の出力。
既定値を足すとき、もうある名前の値は変わらない。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。`ENV` を、起動したときの環境変数の Hash を中に持つオブジェクトに書き換えて読めるようになった。

## 信頼する基盤

- `harness/source_rewrite_env.rb`: ENV を代わりのオブジェクトにしても、同じに動くこと
- `harness/library_sources/env.rb`: 代わりのクラスのメソッドが、CRuby の ENV と同じ値・例外・順になること
- 動いている間に、ほかのもの（子プロセス、C の拡張）が環境変数を変えないこと

確かめているのは `harness/env_check.rb`（`make check` の `env-check`）。
