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
#print axioms SpinelSem.DSL.IExpr.eval_toExpr
#print axioms SpinelSem.DSL.BExpr.eval_toExpr
#print axioms SpinelSem.DSL.IExpr.denoteM_spinel
#print axioms SpinelSem.DSL.IExpr.denoteM_cruby

-- 主要定理（Correct.lean の主張。性質ごと: 一般の正しさと範囲の境界）
#print axioms SpinelSem.DSL.codegen_correct
#print axioms SpinelSem.DSL.gen_codegen_correct
#print axioms SpinelSem.DSL.gen_codegen_out_of_range
#print axioms SpinelSem.DSL.gen_codegen_spinel_iff

-- 出力先ごとの主張（上の系。Correct.lean）
#print axioms SpinelSem.DSL.codegen_correct_cruby
#print axioms SpinelSem.DSL.codegen_correct_spinel
#print axioms SpinelSem.DSL.RecFn.runProgram_correct
#print axioms SpinelSem.DSL.RecFn.eval_body

-- 一般の再帰関数（GenFn）の系（Correct.lean の主張）と部品
#print axioms SpinelSem.DSL.gen_codegen_correct_cruby
#print axioms SpinelSem.DSL.gen_codegen_correct_spinel
#print axioms SpinelSem.DSL.GenFn.runProgram_correct
#print axioms SpinelSem.DSL.GenFn.eval_body
#print axioms SpinelSem.DSL.GExpr.eval_toExpr
#print axioms SpinelSem.DSL.GenFn.denoteM_mono
#print axioms SpinelSem.DSL.GenFn.denote_unique

-- GenFn の例: 2回の再帰の fib
#print axioms SpinelSem.DSL.Examples.fib_wf
#print axioms SpinelSem.DSL.Examples.ack_wf
#print axioms SpinelSem.DSL.Examples.pow2_wf
#print axioms SpinelSem.DSL.Examples.fib_den
#print axioms SpinelSem.DSL.Examples.fib_denotes
#print axioms SpinelSem.DSL.Examples.fibSpec_92
#print axioms SpinelSem.DSL.Examples.fib_inRange
#print axioms SpinelSem.DSL.Examples.fib_codegen_cruby
#print axioms SpinelSem.DSL.Examples.fib_codegen_spinel

-- GenFn の例: / % と gcd
#print axioms SpinelSem.DSL.Examples.gcd_wf
#print axioms SpinelSem.DSL.Examples.digits_wf
#print axioms SpinelSem.DSL.Examples.gcd_den
#print axioms SpinelSem.DSL.Examples.gcd_denotes
#print axioms SpinelSem.DSL.Examples.gcd_inRange
#print axioms SpinelSem.DSL.Examples.gcd_codegen_cruby
#print axioms SpinelSem.DSL.Examples.gcd_codegen_spinel

-- 範囲外の系（GenFn、Spinel モード）と部品
#print axioms SpinelSem.DSL.gen_codegen_range_error_spinel
#print axioms SpinelSem.DSL.GenFn.runProgram_raises
#print axioms SpinelSem.DSL.GenFn.raise_body
#print axioms SpinelSem.DSL.GExpr.raise_toExpr
#print axioms SpinelSem.DSL.GenFn.denoteChecked_inInt64
#print axioms SpinelSem.DSL.Examples.fibSpec_93
#print axioms SpinelSem.DSL.Examples.fib_litsInRange
#print axioms SpinelSem.DSL.Examples.fib_not_inRange
#print axioms SpinelSem.DSL.Examples.fib_codegen_spinel_overflow
