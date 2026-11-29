import SpinelSem
-- 定理を足したら、ここに `#print axioms` を追加する。
-- 許可する axiom は propext / Classical.choice / Quot.sound だけ。

#print axioms SpinelSem.IntMode.check_spinel_eq_cruby
#print axioms SpinelSem.evalLit_spinel_eq_cruby
#print axioms SpinelSem.IntMode.check_cruby
#print axioms SpinelSem.Value.truthy_eq_false_iff
#print axioms SpinelSem.DSL.Examples.fact_wf
#print axioms SpinelSem.DSL.Examples.fibAcc_wf
#print axioms SpinelSem.DSL.Examples.altSquares_wf
#print axioms SpinelSem.DSL.Examples.fact_denote
