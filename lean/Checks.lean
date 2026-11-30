import SpinelSem
import SpinelSem.RubyExamples
import SpinelSem.BalasExamples
import SpinelSem.StringExamples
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

-- BalasRuby 段階1: 翻訳 denote と一般の定理（RubyM.lean / DenoteProof.lean、主張は Correct.lean）
#print axioms SpinelSem.denote_correct_thm
#print axioms SpinelSem.runDenote_correct_thm
#print axioms SpinelSem.denote_correct
#print axioms SpinelSem.runDenote_correct
#print axioms SpinelSem.eval_mono
#print axioms SpinelSem.evalArgs_mono
#print axioms SpinelSem.runTop_mono
#print axioms SpinelSem.denote_of_eval
#print axioms SpinelSem.eval_of_denote
#print axioms SpinelSem.eval_of_denote_open
#print axioms SpinelSem.eval_of_whileLoop
#print axioms SpinelSem.table_eventually
#print axioms SpinelSem.denoteTop_of_runTop
#print axioms SpinelSem.runTop_of_denoteTop
#print axioms SpinelSem.RubyM.ite_bind
#print axioms SpinelSem.runProgram_of_noWhile
#print axioms SpinelSem.DSL.RecFn.program_noWhile
#print axioms SpinelSem.DSL.GenFn.program_noWhile
#print axioms SpinelSem.DSL.GenFn.programMany_noWhile

-- 読める Lean のコードについて仕様を証明するための補題（RubyMLemmas.lean）
#print axioms SpinelSem.whileLoop_of_inv
#print axioms SpinelSem.whileM_of_inv
#print axioms SpinelSem.whileM_inv_eq
#print axioms SpinelSem.table_call
#print axioms SpinelSem.table_call_pure
#print axioms SpinelSem.table_call_error
#print axioms SpinelSem.callsProgram_correct
#print axioms SpinelSem.Env.lookup_set_self
#print axioms SpinelSem.Env.lookup_set_of_ne

-- 生成した読める Lean のコードと翻訳の一致（FromRuby/*.lean の Code）
#print axioms SpinelSem.FromRuby.Fib.Code.fib_eq
#print axioms SpinelSem.FromRuby.Gcd.Code.gcd_eq
#print axioms SpinelSem.FromRuby.Prime.Code.«prime?_eq»
#print axioms SpinelSem.FromRuby.Collatz.Code.«collatz_steps_eq»
#print axioms SpinelSem.FromRuby.EvenOdd.Code.«even?_eq»
#print axioms SpinelSem.FromRuby.EvenOdd.Code.«odd?_eq»

-- 新しい土台からの Ruby のプログラムの定理（BalasExamples.lean）
#print axioms SpinelSem.Balas.fib_call
#print axioms SpinelSem.Balas.fib_call_overflow
#print axioms SpinelSem.Balas.fib_rb_cruby
#print axioms SpinelSem.Balas.fib_rb_spinel
#print axioms SpinelSem.Balas.fib_rb_spinel_overflow
#print axioms SpinelSem.Balas.fib_rb_program
#print axioms SpinelSem.Balas.gcd_call
#print axioms SpinelSem.Balas.gcd_rb_cruby
#print axioms SpinelSem.Balas.gcd_rb_spinel
#print axioms SpinelSem.Balas.gcd_rb_program
#print axioms SpinelSem.Balas.evenOdd_call
#print axioms SpinelSem.Balas.even_rb
#print axioms SpinelSem.Balas.evenOdd_rb_program
#print axioms SpinelSem.Balas.prime_iff
#print axioms SpinelSem.Balas.prime_body
#print axioms SpinelSem.Balas.prime_call
#print axioms SpinelSem.Balas.prime_rb
#print axioms SpinelSem.Balas.prime_rb_program
#print axioms SpinelSem.Balas.collatzCheck_sound
#print axioms SpinelSem.Balas.collatz_body
#print axioms SpinelSem.Balas.collatz_call
#print axioms SpinelSem.Balas.collatz_rb
#print axioms SpinelSem.Balas.collatz_rb_program

-- 段階2: String の補題（StringLemmas.lean、RubyMLemmas.lean の simp の集合 rubym）
#print axioms SpinelSem.fits_iff
#print axioms SpinelSem.Env.lookup_cons
#print axioms SpinelSem.RubyM.ite_run
#print axioms SpinelSem.evalStr_of_ascii
#print axioms SpinelSem.strLit_run
#print axioms SpinelSem.evalBinOp_eq_str
#print axioms SpinelSem.evalBinOp_ne_str
#print axioms SpinelSem.putsLine_str
#print axioms SpinelSem.evalBinOp_mod_nat
#print axioms SpinelSem.evalBinOp_div_nat
#print axioms SpinelSem.strIndex_of_lt
#print axioms SpinelSem.isDigit_toNat
#print axioms SpinelSem.putsLine_toString_nat
#print axioms SpinelSem.isAscii_toString_nat
#print axioms SpinelSem.readDec_digits
#print axioms SpinelSem.strToI_toString_nat
#print axioms SpinelSem.callProgram_correct
#print axioms SpinelSem.denoteTop_callsE
#print axioms SpinelSem.callsProgramE_correct
#print axioms SpinelSem.denoteArgs_str
#print axioms SpinelSem.FromRuby.FizzBuzz.Code.«fizzbuzz_eq»
#print axioms SpinelSem.FromRuby.FizzBuzz.Code.«fizzbuzz_upto_eq»
#print axioms SpinelSem.FromRuby.DigitsStr.Code.«digits_str_eq»
#print axioms SpinelSem.FromRuby.Palindrome.Code.«reverse_eq»
#print axioms SpinelSem.FromRuby.Palindrome.Code.«palindrome?_eq»

-- 段階2: String を使う Ruby のプログラムの定理（StringExamples.lean）
#print axioms SpinelSem.Balas.putsLine_fizzSpec
#print axioms SpinelSem.Balas.fizzbuzz_call
#print axioms SpinelSem.Balas.fizzbuzz_upto_body
#print axioms SpinelSem.Balas.fizzbuzz_upto_call
#print axioms SpinelSem.Balas.fizzbuzz_rb
#print axioms SpinelSem.Balas.fizzbuzz_program_eq
#print axioms SpinelSem.Balas.fizzbuzz_rb_program
#print axioms SpinelSem.Balas.digits_call
#print axioms SpinelSem.Balas.digits_str_rb
#print axioms SpinelSem.Balas.reverse_body
#print axioms SpinelSem.Balas.reverse_call
#print axioms SpinelSem.Balas.palindrome_call
#print axioms SpinelSem.Balas.palindrome_rb
#print axioms SpinelSem.Balas.reverse_rb
#print axioms SpinelSem.Balas.palindrome_program_eq
#print axioms SpinelSem.Balas.palindrome_rb_program
#print axioms SpinelSem.Balas.to_s_to_i_rb
