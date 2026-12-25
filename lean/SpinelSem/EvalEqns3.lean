import SpinelSem.Eval
import SpinelSem.MatchEqns

/-!
# 評価器の match の等式（3/4）

`EvalEqns.lean` が使う等式の一部。Lean は1つのファイルの中ではこの等式を並列に作れないので、同じくらいの時間になるように4つのファイルに分けた。
-/

namespace SpinelSem

share_match_eqns blockSendO frangeSend evalSendMore hashSendCore

end SpinelSem
