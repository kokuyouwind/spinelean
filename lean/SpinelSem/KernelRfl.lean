import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.AuxLemma

/-!
# カーネルだけで計算する `rfl`

`rfl` は、まずタクティクの側で両辺を計算し、そのあとカーネルがもう一度計算する。閉じた大きな項では、タクティクの側の計算が
カーネルより遅い。`kernel_rfl` は `Eq.refl` をそのまま渡し、計算をカーネルに1回だけさせる（`decide +kernel` の等式版）。
確かめるのはカーネルなので、信頼する基盤は増えない。
-/

open Lean Elab Tactic Meta

/-- 変数を含まない等式 `a = b` を `Eq.refl b` で示す。`a` と `b` の計算はカーネルがする。 -/
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let some (_, _, rhs) := type.eq? | throwError "kernel_rfl: 等式ではない{indentExpr type}"
  if type.hasFVar || type.hasMVar then throwError "kernel_rfl: 変数を含む{indentExpr type}"
  goal.assign (mkConst (← mkAuxLemma [] type (← mkEqRefl rhs)))
  replaceMainGoal []
