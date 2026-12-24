# `instance_exec`・Method の値・中身のわからない Proc を渡す形（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-instance-exec.md](../../decisions/2026-12-24-instance-exec.md)。

## 補題と定理

`lean/SpinelSem/InstanceExecLemmas.lean`:

- `dispatch_exec`・`table_exec_call`: `instance_exec` の呼び出しは、Proc の環境の self を受け手に替え、引数を束縛して本体を実行する
- `lookup_self_rebindSelf`・`lookup_rebindSelf`: 替えた後の環境で、self は受け手、ほかの変数は元のまま

`lean/SpinelSem/Specs/TankExec.lean`（`tests/programs/tank_exec.rb`）:

- `filled_run`: `filled(tank, k)` は、`tank` の `@level` の値を `v` とすると `v * k + 1` を返す。`tank` のクラスとほかのインスタンス変数は何でもよい。
  途中の値が Integer の範囲に収まること。ヒープの末尾にブロックの Proc を足すほかは、状態を変えない
- `program_output`: ファイル全体の出力

`DenoteProof.lean` に `invokeBlockN`・`invokeProcArgN`・`procApplyO` の一致の補題と、`invokeBlockO_eq`・`invokeProcArgO_eq` を足した。
公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし（既存の定理の文面は同じ。評価器の定義が広がったので、評価器についての定理が述べる範囲も下のとおり広がる）。

## 意味論の範囲

- Proc の内部のメソッド `%exec`・`%exec_main`・`%exec_splat`（Ruby のメソッド名には使えない名前）で、self を替えて Proc を呼べる
- 可変長引数 `*r` のあるメソッドにブロック・`&p` を渡せる（これまでは対象外）

## 信頼する基盤

Ruby ソースから意味論の AST への変換に、次が加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- `harness/ast_instance_exec.rb`: ブロックの中のレシーバのない呼び出し・インスタンス変数・`self` を、替わった後の self のものとして読むこと
- `harness/ast_block_pass.rb`: 組み込みのメソッドがブロックに渡す値の数の表、`K.instance_method(:f).bind_call(o)` を `K#f` の呼び出しに読むこと
- `harness/source_rewrite_methods.rb`: 受け手のクラスから見つかるメソッド、`arity`・`parameters`・`owner` を文面から決めること
- `harness/core_methods.rb` に、組み込みの値のクラスが持つ public のメソッドの表を足した（`tables-check` が CRuby と照合する）

確かめているのは `harness/instance_exec_check.rb` と `harness/source_rewrite_check.rb`。
