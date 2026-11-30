import SpinelSem
import SpinelSem.RubyExamples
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

-- 主要定理（Correct.lean の主張）
#print axioms SpinelSem.DSL.gen_codegen_correct
#print axioms SpinelSem.DSL.gen_codegen_exact
#print axioms SpinelSem.DSL.codegen_correct
#print axioms SpinelSem.DSL.codegen_exact
#print axioms SpinelSem.DSL.codegen_correct_cruby
#print axioms SpinelSem.DSL.codegen_correct_spinel
#print axioms SpinelSem.DSL.RecFn.runProgram_correct
#print axioms SpinelSem.DSL.RecFn.eval_body

-- 一般の再帰関数（GenFn）の主要定理（Correct.lean の主張）と部品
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

-- 範囲外の定理（GenFn、Spinel モード）と部品
#print axioms SpinelSem.DSL.gen_codegen_range_error_spinel
#print axioms SpinelSem.DSL.GenFn.runProgram_raises
#print axioms SpinelSem.DSL.GenFn.raise_body
#print axioms SpinelSem.DSL.GExpr.raise_toExpr
#print axioms SpinelSem.DSL.GenFn.denoteChecked_inInt64
#print axioms SpinelSem.DSL.Examples.fibSpec_93
#print axioms SpinelSem.DSL.Examples.fib_litsInRange
#print axioms SpinelSem.DSL.Examples.fib_not_inRange
#print axioms SpinelSem.DSL.Examples.fib_codegen_spinel_overflow

-- RecFn の遅延版のモデル（RecLazy.lean）: 統一版と境界の定理の部品と例
#print axioms SpinelSem.DSL.RecFn.denoteL_cruby
#print axioms SpinelSem.DSL.RecFn.denoteL_mono
#print axioms SpinelSem.DSL.RecFn.inRangeLazy_of_inRange
#print axioms SpinelSem.DSL.RecFn.eval_bodyL
#print axioms SpinelSem.DSL.RecFn.runProgram_correctL
#print axioms SpinelSem.DSL.IExpr.evalL_toExpr
#print axioms SpinelSem.DSL.IExpr.raiseL_toExpr
#print axioms SpinelSem.DSL.RecFn.raise_body
#print axioms SpinelSem.DSL.RecFn.runProgram_raisesL
#print axioms SpinelSem.DSL.Examples.lazyRec_wf
#print axioms SpinelSem.DSL.Examples.lazyRec_strict
#print axioms SpinelSem.DSL.Examples.lazyRec_codegen_spinel

-- Ruby の AST → GenFn の持ち上げ（Lift.lean / LiftProof.lean）: 主張（Correct.lean）と部品
#print axioms SpinelSem.DSL.lift_method_correct
#print axioms SpinelSem.DSL.lift_program_correct
#print axioms SpinelSem.DSL.liftExpr_sound
#print axioms SpinelSem.DSL.liftMethod_sound
#print axioms SpinelSem.DSL.liftProgram_sound
#print axioms SpinelSem.DSL.GenFn.call_evals
#print axioms SpinelSem.DSL.GenFn.runTop_calls
#print axioms SpinelSem.DSL.GenFn.programMany_correct

-- Ruby で書いたプログラムの定理（RubyExamples.lean。FromRuby/*.lean は tests/programs/*.rb の生成物）
#print axioms SpinelSem.FromRuby.fib_lift
#print axioms SpinelSem.FromRuby.fib_lift_program
#print axioms SpinelSem.FromRuby.fib_codegen_eq
#print axioms SpinelSem.FromRuby.fib_rb_cruby
#print axioms SpinelSem.FromRuby.fib_rb_spinel
#print axioms SpinelSem.FromRuby.fib_rb_spinel_overflow
#print axioms SpinelSem.FromRuby.fibSpec_20
#print axioms SpinelSem.FromRuby.fib_rb_program
#print axioms SpinelSem.FromRuby.gcd_lift
#print axioms SpinelSem.FromRuby.gcd_lift_program
#print axioms SpinelSem.FromRuby.gcd_rb_cruby
#print axioms SpinelSem.FromRuby.gcd_rb_spinel
#print axioms SpinelSem.FromRuby.gcd_rb_program
