import SpinelSem.EvalEqns1
import SpinelSem.EvalEqns2
import SpinelSem.EvalEqns3
import SpinelSem.EvalEqns4

/-!
# 評価器の match の等式を前もって作る

`match` を開くための等式（`MatchEqns.lean`）のうち、枝の多いものを `EvalEqns1.lean`〜`EvalEqns4.lean` で1度だけ作り、ほかのファイルで使い回す。
評価器を開く証明のファイルは、`Eval.lean` でなくこのファイルを import する。`Eval.lean` に置かないのは、実行だけの版（`SpinelRunOnly.lean`）が
Lean 本体のモジュールを読み込まずにすぐ起動できるようにするため。
-/
