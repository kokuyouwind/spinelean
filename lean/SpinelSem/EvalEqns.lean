import SpinelSem.Eval
import SpinelSem.MatchEqns

/-!
# 評価器の match の等式を前もって作る

`match` を開くための等式（`MatchEqns.lean`）のうち、枝の多いものをここで1度だけ作り、ほかのファイルで使い回す。評価器を開く証明の
ファイルは、`Eval.lean` でなくこのファイルを import する。`Eval.lean` に置かないのは、実行だけの版（`SpinelRunOnly.lean`）が Lean 本体の
モジュールを読み込まずにすぐ起動できるようにするため。`theorem` に分けてあるのは、並列に作るため。
-/

namespace SpinelSem

theorem arrFrozenO_match_eqns : True := by make_match_eqns arrFrozenO; trivial
theorem blockSendO_match_eqns : True := by make_match_eqns blockSendO; trivial
theorem evalSend_match_eqns : True := by make_match_eqns evalSend; trivial
theorem nilConvO_match_eqns : True := by make_match_eqns nilConvO; trivial
theorem strSendMore_match_eqns : True := by make_match_eqns strSendMore; trivial
theorem hashSendCore_match_eqns : True := by make_match_eqns hashSendCore; trivial
theorem evalSendMore_match_eqns : True := by make_match_eqns evalSendMore; trivial
theorem stepMoreO_match_eqns : True := by make_match_eqns stepMoreO; trivial
theorem strOwnO_match_eqns : True := by make_match_eqns strOwnO; trivial
theorem strAllocO_match_eqns : True := by make_match_eqns strAllocO; trivial
theorem classAncestors_match_eqns : True := by make_match_eqns classAncestors; trivial
theorem frangeSend_match_eqns : True := by make_match_eqns frangeSend; trivial

share_match_eqns arrFrozenO blockSendO evalSend nilConvO strSendMore hashSendCore evalSendMore
  stepMoreO strOwnO strAllocO classAncestors frangeSend strMiscSend strBlockO strMutRunO hashBangSendO

end SpinelSem
