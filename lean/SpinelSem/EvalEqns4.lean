import SpinelSem.Eval
import SpinelSem.MatchEqns

/-!
# 評価器の match の等式（4/4）

`EvalEqns.lean` が使う等式の一部。Lean は1つのファイルの中ではこの等式を並列に作れないので、同じくらいの時間になるように4つのファイルに分けた。
-/

namespace SpinelSem

share_match_eqns nilConvO strAllocO stepMoreO strBlockO strMiscSend strMutRunO hashBangSendO classAncestors

end SpinelSem
