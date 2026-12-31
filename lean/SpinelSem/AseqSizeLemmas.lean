import SpinelSem.AseqLemmas

/-!
# ArithmeticSequence の `size`・`last` と、Range の `step` で作る形

docs/decisions/2026-12-04-aseq-size-last.md。
-/

namespace SpinelSem

/-! ## 内部の配列の `%aseq_size` -/

/-- 整数の列の `size`・`last` の式に出てくる値（終わりと始まりの差・`len_1`・幅と `len_1` の積・最後の値と、その1つ前・1つ後）が、
Spinel モードでも int64 に収まること。CRuby モードではいつも成り立つ。 -/
def AseqFits (m : IntMode) (a b s : Int) : Prop :=
  Fits m (b - a) ∧ Fits m ((b - a).fdiv s) ∧ Fits m (s * (b - a).fdiv s) ∧ Fits m (a + s * (b - a).fdiv s) ∧
  Fits m ((b - a).fdiv s + 1) ∧ Fits m (a + s * (b - a).fdiv s - s)

theorem aseqFits_cruby (a b s : Int) : AseqFits .cruby a b s := by
  simp [AseqFits, fits_cruby]

/-- `len_1` の大きさは、幅との積の大きさを越えない。 -/
theorem abs_le_mul_abs {l s : Int} (hs : s ≠ 0) : l.natAbs ≤ (l * s).natAbs := by
  rw [Int.natAbs_mul]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 hs)

/-- **始まり・終わり・幅がどれも 2^60 以下の大きさなら、`size`・`last` の式はどのモードでもあふれない。** -/
theorem aseqFits_of_bounds {m : IntMode} {a b s : Int} (hs : s ≠ 0)
    (ha : a.natAbs ≤ 2 ^ 60) (hb : b.natAbs ≤ 2 ^ 60) (hs' : s.natAbs ≤ 2 ^ 60) : AseqFits m a b s := by
  have hl := abs_le_mul_abs (l := (b - a).fdiv s) hs
  have hm : (b - a).fdiv s * s = b - a - (b - a).fmod s := by
    have := Int.fmod_add_fdiv_mul (b - a) s; omega
  have hr : ((b - a).fmod s).natAbs < s.natAbs := by
    rcases Int.lt_or_gt_of_ne hs with hn | hp
    · have := (fdiv_bounds_neg (d := b - a) hn).2; omega
    · have := (fdiv_bounds_pos (d := b - a) hp).2; omega
  have hc : s * (b - a).fdiv s = (b - a).fdiv s * s := Int.mul_comm _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply fits_of_le <;> simp only [int64Min, int64Max] <;> omega

theorem builtinEnumTarget_arrAseqSize :
    builtinEnumTarget? "Array#%aseq_size" = some (enumMethod "Array" "%aseq_size" [] [] aseqSizeE, false) := by
  kernel_rfl

theorem arr_aseq_size_int {ms : Methods} {k w : Nat} {r : Value} {a b s : Int} {x : Bool} {c : Ctx} {st : St}
    (hms : NoDef ms "Array#%aseq_size") (hw : arrGet st.heap w = some [r, .int a, .int b, .int s, .bool x])
    (hs : s ≠ 0) (hfit : AseqFits c.mode a b s) :
    table ms (k + 1) "Array#%aseq_size" [.ref "Array" w] c st = (.ok (.int (aseqIntSize a b s x)), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := hfit
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrAseqSize, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : aseqSizeE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [aseqSizeE, aseqAllIntE, aseqLen1E, aseqAt, denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey,
    denoteArgs_cons, denoteArgs_nil, dispatch_array, arraySendO, hw, arrIndex, normIndex, isAVH, isAV, Value.className,
    classAncestors, objectTail, reservedClassNames, var, assign, evalBinOp_sub f1, evalBinOp_div hs f2, Env.set, aseqLenV, evalBinOp_mul f3, evalBinOp_add f4, evalBinOp_add f5]
  unfold aseqIntSize
  cases x <;> by_cases hl : (b - a).fdiv s < 0 <;> by_cases he : a + s * (b - a).fdiv s = b <;> simp [hl, he, catchRetO]

/-! ## ArithmeticSequence の `size` -/

theorem builtinEnumTarget_enumrSize :
    builtinEnumTarget? "Enumerator#size" =
      some (enumMethod "Enumerator" "size" [] [] enumrSizeE, false) := by
  kernel_rfl

theorem enumr_aseq_size {ms : Methods} {k a w : Nat} {fs : List (String × Value)} {r : Value} {a' b s : Int} {x : Bool}
    {c : Ctx} {st : St}
    (hms : NoDef ms "Enumerator#size") (hms1 : NoDef ms "Array#%aseq_size")
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet st.heap w = some [r, .int a', .int b, .int s, .bool x]) (hs : s ≠ 0) (hfit : AseqFits c.mode a' b s) :
    table ms (k + 2) "Enumerator#size" [.ref "Enumerator" a] c st = (.ok (.int (aseqIntSize a' b s x)), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrSize, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrSizeE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [enumrSizeE, aseqP, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hmeth, hrecv, List.lookup, denoteArgs_nil]
  simp [dispatch, dispatchO, show enumFallback "Array" "%aseq_size" false = true from by decide, methodKey]
  rw [arr_aseq_size_int (st := { env := [("self", Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames })
    hms1 hw hs hfit]
  simp [catchRetO]

/-! ## 内部の配列の `%aseq_last` -/

/-- 整数の列の `last` の式（CRuby の `arith_seq_last`）: `始まり + 幅 * len_1`、端を含まずにそれが終わりと等しければ幅を1つ戻す。 -/
def aseqIntLast (a b s : Int) (x : Bool) : Int :=
  if x = true ∧ a + s * (b - a).fdiv s = b then a + s * (b - a).fdiv s - s else a + s * (b - a).fdiv s

theorem builtinEnumTarget_arrAseqLast :
    builtinEnumTarget? "Array#%aseq_last" = some (enumMethod "Array" "%aseq_last" [cmpA] [enumOptU] aseqLastE, false) := by
  kernel_rfl

theorem arr_aseq_last_int {ms : Methods} {k w : Nat} {r : Value} {a b s : Int} {x : Bool} {c : Ctx} {st : St}
    (hms : NoDef ms "Array#%aseq_last") (hw : arrGet st.heap w = some [r, .int a, .int b, .int s, .bool x])
    (hs : s ≠ 0) (hfit : AseqFits c.mode a b s) :
    table ms (k + 1) "Array#%aseq_last" [.ref "Array" w] c st =
      (.ok (if (b - a).fdiv s < 0 then .nil else .int (aseqIntLast a b s x)), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hfit
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrAseqLast, invokeBuiltinO, invokeDefO, enumMethod,
    MethodDef.optOk, MethodDef.withDefaults]
  have hpr : (defaultsPrefix [(cmpA, enumOptU)] aseqLastE).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [defaultsPrefix, enumOptU, aseqLastE, aseqAllIntE, aseqLen1E, aseqAt, denote, rubym, selfVal, evalSelf, liftE,
    List.lookup, selfKey, denoteArgs_cons, denoteArgs_nil, dispatch_array, arraySendO, hw, arrIndex, normIndex, isAVH, isAV,
    Value.className, classAncestors, objectTail, reservedClassNames, var, assign, evalBinOp_sub f1, evalBinOp_div hs f2,
    Env.set, aseqLenV, aseqLastV, aseqAdjV, enumU, cmpA, evalBinOp_mul f3, evalBinOp_add f4, evalBinOp_sub f6]
  unfold aseqIntLast
  cases x <;> by_cases hl : (b - a).fdiv s < 0 <;> by_cases he : a + s * (b - a).fdiv s = b <;> simp [hl, he, catchRetO]

/-- `Enumerator#last` の本体（ArithmeticSequence なら内部の配列の `%aseq_last`）。 -/
def enumrLastE : Expr :=
  aseqOrE "last" (.ite (.var enumU) (.send (.ivar enumrRecv) "%aseq_last" []) (.send (.ivar enumrRecv) "%aseq_last" [.var cmpA]))

theorem builtinEnumTarget_enumrLast :
    builtinEnumTarget? "Enumerator#last" = some (enumMethod "Enumerator" "last" [cmpA] [enumOptU] enumrLastE, false) := by
  kernel_rfl

/-- **ArithmeticSequence の引数なしの `last`**（Integer の列）: `len_1` が負なら nil、ほかは `aseqIntLast`。 -/
theorem enumr_aseq_last {ms : Methods} {k a w : Nat} {fs : List (String × Value)} {r : Value} {a' b s : Int} {x : Bool}
    {c : Ctx} {st : St}
    (hms : NoDef ms "Enumerator#last") (hms1 : NoDef ms "Array#%aseq_last")
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet st.heap w = some [r, .int a', .int b, .int s, .bool x]) (hs : s ≠ 0) (hfit : AseqFits c.mode a' b s) :
    table ms (k + 2) "Enumerator#last" [.ref "Enumerator" a] c st =
      (.ok (if (b - a').fdiv s < 0 then .nil else .int (aseqIntLast a' b s x)), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrLast, invokeBuiltinO, invokeDefO, enumMethod,
    MethodDef.optOk, MethodDef.withDefaults]
  have hpr : (defaultsPrefix [(cmpA, enumOptU)] enumrLastE).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [defaultsPrefix, enumOptU, enumrLastE, aseqOrE, aseqP, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf,
    hmeth, hrecv, List.lookup, denoteArgs_nil, var, assign, Env.set, enumU, cmpA]
  simp [dispatch, dispatchO, show enumFallback "Array" "%aseq_last" false = true from by decide, methodKey]
  have e := arr_aseq_last_int (k := k) (st := ⟨[("%a", Value.nil), ("%u", Value.bool true), ("self", Value.ref "Enumerator" a)], st.out, st.heap, st.frames⟩) hms1 hw hs hfit
  rw [e]
  simp [catchRetO]

/-! ## `size`・`last` と `each` が渡す値の列 -/

/-- **`size` は `each` が渡す値の数**: CRuby が式で求める長さは `stepVals`（`each`・`to_a` の値の列）の長さと同じ。 -/
theorem aseqIntSize_eq_length (a b s : Int) (x : Bool) :
    aseqIntSize a b s x = ((stepVals a b x s).length : Int) := by
  have := aseqIntSize_nonneg a b s x
  simp only [stepVals_length]; omega

/-- **`last` は `each` が渡す最後の値**: 列が空でなければ、`len_1` は負でなく、CRuby の `last` の式は `stepVals` の最後の値。 -/
theorem aseqIntLast_eq_getLast {a b s : Int} {x : Bool} (hne : stepVals a b x s ≠ []) :
    ¬ (b - a).fdiv s < 0 ∧ (stepVals a b x s).getLast? = some (.int (aseqIntLast a b s x)) := by
  have hlen : 0 < (stepVals a b x s).length := List.length_pos_iff.2 hne
  rw [stepVals_length] at hlen
  have hpos : 0 < aseqIntSize a b s x := by omega
  have hl : ¬ (b - a).fdiv s < 0 := by
    intro h; unfold aseqIntSize at hpos; simp [h] at hpos
  refine ⟨hl, ?_⟩
  rw [List.getLast?_eq_getElem?]
  have hi : (stepVals a b x s).length - 1 < (stepVals a b x s).length := by
    have := List.length_pos_iff.2 hne; omega
  rw [List.getElem?_eq_getElem hi, stepVals_getElem, stepVals_length]
  congr 2
  unfold aseqIntLast
  unfold aseqIntSize at hpos ⊢
  simp only [hl, ite_false] at hpos ⊢
  generalize (b - a).fdiv s = l at hpos hl ⊢
  by_cases h : x = true ∧ a + s * l = b
  · simp only [h, and_self, ite_true] at hpos ⊢
    have : (((l.toNat - 1 : Nat)) : Int) = l - 1 := by omega
    rw [this, Int.sub_mul, Int.one_mul, Int.mul_comm]; omega
  · simp only [h, ite_false] at hpos ⊢
    have : (((l + 1).toNat - 1 : Nat) : Int) = l := by omega
    rw [this, Int.mul_comm]

/-- **終わりを含まない空の列の `last`**（CRuby のとおり）: `(a...a).step(s)` は値を渡さないが、`len_1` は 0 なので `last` は nil に
ならず `a - s` を返す。 -/
theorem aseqIntLast_excl_empty (a s : Int) :
    stepVals a a true s = [] ∧ ¬ (a - a).fdiv s < 0 ∧ aseqIntLast a a s true = a - s := by
  have h0 : (a - a).fdiv s = 0 := by simp [Int.sub_self, Int.fdiv]
  refine ⟨?_, by omega, by simp [aseqIntLast]⟩
  rw [← List.length_eq_zero_iff, stepVals_length]
  simp [aseqIntSize]

end SpinelSem

namespace SpinelSem

/-! ## Range の `step` で作る -/

theorem dispatch_range_begin (call : Callee) (a b : Int) (x : Bool) (c : Ctx) (st : St) :
    dispatch call (.range a b x) "begin" [] c st = (.ok (.int a), st) := by
  simp [dispatch, dispatchO, show enumFallback "Range" "begin" false = false from by decide, primSendO, runtimeName]
  rfl

theorem dispatch_range_end (call : Callee) (a b : Int) (x : Bool) (c : Ctx) (st : St) :
    dispatch call (.range a b x) "end" [] c st = (.ok (.int b), st) := by
  simp [dispatch, dispatchO, show enumFallback "Range" "end" false = false from by decide, primSendO, runtimeName]
  rfl

theorem dispatch_range_exclude_end (call : Callee) (a b : Int) (x : Bool) (c : Ctx) (st : St) :
    dispatch call (.range a b x) "exclude_end?" [] c st = (.ok (.bool x), st) := by
  simp [dispatch, dispatchO, show enumFallback "Range" "exclude_end?" false = false from by decide, primSendO, runtimeName]
  rfl

theorem builtinEnumTarget_rangeStep :
    builtinEnumTarget? "Range#step" = some (enumMethod "Range" "step" [cmpA] [enumOptU] aseqRangeMakeE, false) := by
  kernel_rfl

theorem range_step_aseq {ms : Methods} {k : Nat} {a b s : Int} {x : Bool} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Range#step") (hs : s ≠ 0) :
    ∃ fs, dispatch (table ms (k + 2)) (.range a b x) "step" [.int s] c st =
      (.ok (.ref "Enumerator" (st.heap.length + 1)),
        { st with heap := st.heap ++ [.arr [.range a b x, .int a, .int b, .int s, .bool x], .fields fs] }) ∧
      EnumSt (st.heap ++ [.arr [.range a b x, .int a, .int b, .int s, .bool x], .fields fs]) (st.heap.length + 1)
        (.ref "Array" st.heap.length) (.sym aseqName) .nil 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  simp [dispatch, dispatchO, show enumFallback "Range" "step" false = true from by decide]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_rangeStep, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : aseqRangeMakeE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hnil : isAVH st.heap (.int a) "NilClass" = false := rfl
  simp [aseqRangeMakeE, aseqMakeE, hnil, enumU, Env.lookup, Value.truthy, denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons, denoteArgs_nil,
    newObj, ctorName, methodKey, var, cmpA, table_succ, dispatch_range_begin, dispatch_range_end, dispatch_range_exclude_end]
  simp [hs, arrLit, bindO, invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  obtain ⟨h7, h8, h9⟩ := hms "Enumerator#%aseq_form" (by decide)
  have hpr3 : aseqFormE.hasProcRet = false := by decide
  simp [denote, rubym, var, Env.lookup, List.lookup, enumU, Value.truthy, aseqFormName, table_succ, invokeO,
    methodKey, h7, h8, h9, procCallName, builtinEnumTarget_aseqForm, invokeBuiltinO, invokeDefO, enumMethod, hpr3, withHomeO_false]
  simp [aseqFormE, aseqP, denote, rubym, ivar, ivarO, ivarSet, ivarSetO, curRef, selfVal, evalSelf, liftE, List.lookup, selfKey,
    fieldsGet, Env.lookup, Env.set, St.setHeap, enumrMeth, aseqFormIvar, cmpA, var, catchRetO, ctorKey, bindO]
  refine ⟨[("@%form", Value.sym "step:s"), ("@%arg", Value.nil), ("@%meth", Value.sym aseqName),
      ("@%recv", Value.ref "Array" st.heap.length)],
    by simp [fieldsGet], ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, Value.truthy]

theorem builtinEnumTarget_rangeMod :
    builtinEnumTarget? "Range#%range_mod" = some (enumMethod "Range" rangeModName [cmpA] []
      (.send (.send .self "step" [.var cmpA]) aseqFormName [.sym "%:s"]), false) := by
  with_unfolding_all rfl

/-- **`(a..b) % s`**（`harness/ast.rb` が `%range_mod` に読む。`s ≠ 0`）: `range_step_aseq` と同じ内部の配列と ArithmeticSequence を作る
（書き方の印だけが `%:s`。docs/decisions/2026-12-21-aseq-inspect.md）。 -/
theorem range_mod_aseq {ms : Methods} {k : Nat} {a b s : Int} {x : Bool} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Range#step") (hr2 : NoDef ms "Range#%range_mod") (hs : s ≠ 0) :
    ∃ fs, dispatch (table ms (k + 3)) (.range a b x) "%range_mod" [.int s] c st =
      (.ok (.ref "Enumerator" (st.heap.length + 1)),
        { st with heap := st.heap ++ [.arr [.range a b x, .int a, .int b, .int s, .bool x], .fields fs] }) ∧
      EnumSt (st.heap ++ [.arr [.range a b x, .int a, .int b, .int s, .bool x], .fields fs]) (st.heap.length + 1)
        (.ref "Array" st.heap.length) (.sym aseqName) .nil 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr2
  simp [dispatch, dispatchO, show enumFallback "Range" "%range_mod" false = true from by decide]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_rangeMod, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : (Expr.send (.send .self "step" [.var cmpA]) aseqFormName [.sym "%:s"]).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons, denoteArgs_nil, var, cmpA, Env.lookup]
  obtain ⟨fs, hd, hes⟩ := range_step_aseq (k := k) (a := a) (b := b) (s := s) (x := x) (c := c)
    (st := { st with env := [("self", Value.range a b x), ("%a", Value.int s)] }) hms hr hs
  have hfs : fieldsGet (st.heap ++ [.arr [.range a b x, .int a, .int b, .int s, .bool x], .fields fs]) (st.heap.length + 1) =
      some fs := by simp [fieldsGet]
  have hm : Env.lookup fs enumrMeth = .sym aseqName := by
    obtain ⟨fs0, hf0, -, hm0, -⟩ := hes
    rw [hfs] at hf0
    cases hf0
    exact hm0
  refine ⟨Env.set fs aseqFormIvar (.sym "%:s"), ?_, ?_⟩
  · rw [hd]
    simp [bindO, symLit, liftE]
    rw [dispatch_aseq_form (k := k + 1) hms hfs hm]
    simp [St.setHeap, catchRetO]
  · have h := enumSt_aseq_form (t := "%:s") hfs hes
    simpa [List.set_append] using h

end SpinelSem

namespace SpinelSem

/-! ## 内部の配列の `%aseq_last(n)` -/

/-- `size`・`last(n)` の式に出てくる値がどのモードでもあふれないための前提: CRuby モードか、始まり・終わり・幅がどれも 2^60 以下の大きさ。 -/
def AseqSmall (m : IntMode) (a b s : Int) : Prop :=
  m = .cruby ∨ (a.natAbs ≤ 2 ^ 60 ∧ b.natAbs ≤ 2 ^ 60 ∧ s.natAbs ≤ 2 ^ 60)

theorem heap_set_of_arrGet {h : Heap} {p : Nat} {ys : List Value} (hp : arrGet h p = some ys) : h.set p (.arr ys) = h := by
  unfold arrGet at hp
  split at hp
  · rename_i hx
    cases hp
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hx
    rw [← he]; exact List.set_getElem_self hl
  · cases hp

theorem fits_of_le_fits {m : IntMode} {n z : Int} (hn : Fits m n) (h0 : 0 ≤ z) (h1 : z ≤ n) : Fits m z := by
  rcases hn with h | ⟨h2, h3⟩
  · exact .inl h
  · exact .inr ⟨by simp only [int64Min] at *; omega, by omega⟩

/-- `%aseq_last(n)` の終わりの繰り返しの本体（`%cur` に幅を足して結果の配列に入れ、`n` を1つ減らす）。 -/
def aseqLastBodyE : Expr :=
  .seq (.assign aseqCurV (.binop .add (.var aseqCurV) (aseqAt 3)))
    (.seq (enumPushE enumR (.var aseqCurV)) (.assign cmpA (.binop .sub (.var cmpA) (.int 1))))

/-- `last(n)` が作る値の列: 最後の値 `L` で終わる、幅 `s` の `m` 個。 -/
def lastVals (L s : Int) (m : Nat) : List Value :=
  (List.range m).map (fun j : Nat => .int (L - s * ((m : Int) - 1 - j)))

theorem aseq_last_loop {ms : Methods} {k w p m : Nat} {r : Value} {a b s L : Int} {x : Bool} {c : Ctx} {st : St}
    (hself : List.lookup selfKey st.env = some (.ref "Array" w))
    (hw : arrGet st.heap w = some [r, .int a, .int b, .int s, .bool x])
    (hp : st.heap.length = p + 1) (hpw : w < p)
    (hfit : ∀ i : Int, 0 ≤ i → i ≤ m → Fits c.mode (L - s * i)) (hm : Fits c.mode m) (hfuel : m < c.fuel)
    (hcur : st.env.lookup aseqCurV = .int (L - s * m)) (hn : st.env.lookup cmpA = .int m)
    (hr : st.env.lookup enumR = .ref "Array" p) (hpv : arrGet st.heap p = some []) :
    ∃ st', denote (table ms k) (.whileLoop (.binop .gt (.var cmpA) (.int 0)) aseqLastBodyE) c st = (.ok .nil, st') ∧
      st'.out = st.out ∧ st'.frames = st.frames ∧ st'.env.lookup enumR = .ref "Array" p ∧
      st'.heap = st.heap.set p (.arr (lastVals L s m)) := by
  have hpl : p < st.heap.length := by omega
  have hw' : ∀ q : Heap, q.length = st.heap.length → (∀ i, i ≠ p → q[i]? = st.heap[i]?) → arrGet q w = some [r, .int a, .int b, .int s, .bool x] := by
    intro q hq he
    rw [← hw]; unfold arrGet; rw [he w (by omega)]
  let P : St → Prop := fun s' => ∃ t : Nat, t ≤ m ∧ List.lookup selfKey s'.env = some (.ref "Array" w) ∧
    s'.env.lookup cmpA = .int ((m : Int) - t) ∧ s'.env.lookup aseqCurV = .int (L - s * ((m : Int) - t)) ∧
    s'.env.lookup enumR = .ref "Array" p ∧ s'.heap = st.heap.set p (.arr ((lastVals L s m).take t)) ∧
    s'.out = st.out ∧ s'.frames = st.frames
  let Q : St → Prop := fun s' => s'.out = st.out ∧ s'.frames = st.frames ∧ s'.env.lookup enumR = .ref "Array" p ∧
      s'.heap = st.heap.set p (.arr (lastVals L s m))
  let μ : St → Nat := fun s' => match s'.env.lookup cmpA with | .int z => z.toNat | _ => 0
  have h0 : P st := ⟨0, Nat.zero_le _, hself, by simpa using hn, by simpa using hcur, hr, by
    rw [List.take_zero, heap_set_of_arrGet hpv], rfl, rfl⟩
  have hstep : ∀ s0, P s0 → ∃ vc s1, denote (table ms k) (.binop .gt (.var cmpA) (.int 0)) c s0 = (.ok vc, s1) ∧
      (vc.truthy = true → ∃ v s2, denote (table ms k) aseqLastBodyE c s1 = (.ok v, s2) ∧ P s2 ∧ μ s2 < μ s0) ∧
      (vc.truthy = false → Q s1) := by
    rintro s0 ⟨t, ht, hs0, hn0, hc0, hr0, hh0, ho0, hf0⟩
    have hm0 : Fits c.mode ((m : Int) - t) := fits_of_le_fits hm (by omega) (by omega)
    refine ⟨.bool (decide (t < m)), s0, by simp [denote, rubym, var, hn0, lit_run (fits_zero' _), evalBinOp, intBinOp, liftE], ?_, ?_⟩
    · intro hv
      have htm : t < m := by
        rcases Nat.lt_or_ge t m with h | h
        · exact h
        · simp [Nat.not_lt.2 h, Value.truthy] at hv
      have hf1 := hfit ((m : Int) - t - 1) (by omega) (by omega)
      have hf2 : Fits c.mode ((m : Int) - t - 1) := fits_of_le_fits hm (by omega) (by omega)
      have hw0 : arrGet s0.heap w = some [r, .int a, .int b, .int s, .bool x] :=
        hw' _ (by rw [hh0]; simp) (fun i hi => by rw [hh0, List.getElem?_set_ne (Ne.symm hi)])
      have hp0 : arrGet s0.heap p = some ((lastVals L s m).take t) := by
        rw [hh0]; simp [arrGet, List.getElem?_set_self hpl]
      have he : L - s * ((m : Int) - t) + s = L - s * ((m : Int) - t - 1) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
      have ha1 : evalBinOp c.mode .add (.int (L - s * ((m : Int) - t))) (.int s) = .ok (.int (L - s * ((m : Int) - t - 1))) := by
        rw [evalBinOp_add (by rw [he]; exact hf1), he]
      have hf3 : Fits c.mode 3 := fits_of_le (by decide) (by decide)
      have hf1' : Fits c.mode 1 := fits_of_le (by decide) (by decide)
      simp [aseqLastBodyE, enumPushE, aseqAt, denote, rubym, var, assign, hc0, selfVal, evalSelf, liftE, hs0,
        denoteArgs_cons, denoteArgs_nil, dispatch_array, arraySendO, hw0, arrIndex, normIndex, lit_run hf3, lit_run hf1',
        binop_int, ha1, env_lookup_set_ite, hr0, hp0, hn0, evalBinOp_sub hf2,
        show enumR ≠ aseqCurV by decide, show cmpA ≠ aseqCurV by decide]
      have htk : (lastVals L s m).take (t + 1) = (lastVals L s m).take t ++ [.int (L - s * ((m : Int) - t - 1))] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [lastVals]; omega)]
        simp only [lastVals, List.getElem_map, List.getElem_range, Option.toList_some]
        rw [show (m : Int) - 1 - (t : Int) = (m : Int) - t - 1 by omega]
      refine ⟨_, _, ⟨rfl, rfl⟩, ⟨t + 1, htm, ?_, ?_, ?_, ?_, ?_, ho0, hf0⟩, ?_⟩
      · simp only [Env.set, List.lookup, lookup_filter1]
        simp only [selfKey] at hs0
        simp [selfKey, cmpA, aseqCurV, hs0]
      · rw [Env.lookup_set_self]; congr 1; omega
      · rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self,
          show (m : Int) - ((t + 1 : Nat) : Int) = (m : Int) - t - 1 by omega]
      · rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_of_ne _ _ (by decide), hr0]
      · simp only [hh0, List.set_set, htk]
      · simp only [μ, Env.lookup_set_self, hn0]; omega
    · intro hv
      have htm : t = m := by
        rcases Nat.lt_or_ge t m with h | h
        · simp [h, Value.truthy] at hv
        · omega
      subst htm
      exact ⟨ho0, hf0, hr0, by rw [hh0, List.take_of_length_le (by simp [lastVals])]⟩
  obtain ⟨s', h1, ho, hf, hr', hh⟩ := whileM_inv_eq rfl P Q μ hstep h0 (by simp [μ, hn]; omega)
  exact ⟨s', by simpa [denote] using h1, ho, hf, hr', hh⟩

/-- `len_1` が負でなければ、`last` の式は `始まり + 幅 * (長さ - 1)`。 -/
theorem aseqIntLast_eq {a b s : Int} {x : Bool} (hl : ¬ (b - a).fdiv s < 0) :
    aseqIntLast a b s x = a + s * (aseqIntSize a b s x - 1) := by
  unfold aseqIntLast aseqIntSize
  simp only [hl, ite_false]
  split
  · rw [Int.mul_sub, Int.mul_one]; omega
  · rw [show (b - a).fdiv s + 1 - 1 = (b - a).fdiv s by omega]

/-- **`last(n)` は `each` が渡す値の最後の `n` 個**: `n` を長さで頭打ちにした `n'` 個の、`last` で終わる値の列は、
`stepVals` から先頭の `長さ - n` 個を除いたもの。 -/
theorem lastVals_eq_drop {a b s n : Int} {x : Bool} (hl : ¬ (b - a).fdiv s < 0) (hn : 0 ≤ n) :
    lastVals (aseqIntLast a b s x) s (if aseqIntSize a b s x < n then aseqIntSize a b s x else n).toNat =
      (stepVals a b x s).drop ((aseqIntSize a b s x).toNat - n.toNat) := by
  rw [aseqIntLast_eq hl]
  have h0 := aseqIntSize_nonneg a b s x
  apply List.ext_getElem
  · simp only [lastVals, List.length_map, List.length_range, List.length_drop, stepVals_length]
    split <;> omega
  · intro j h1 h2
    simp only [lastVals, List.length_map, List.length_range] at h1
    simp only [lastVals, List.getElem_map, List.getElem_range, List.getElem_drop, stepVals_getElem]
    congr 1
    have hK : ((((aseqIntSize a b s x).toNat - n.toNat + j : Nat)) : Int) = aseqIntSize a b s x - (if aseqIntSize a b s x < n then aseqIntSize a b s x else n) + j := by split <;> omega
    have hm : (((if aseqIntSize a b s x < n then aseqIntSize a b s x else n).toNat : Nat) : Int) = (if aseqIntSize a b s x < n then aseqIntSize a b s x else n) := by split <;> omega
    rw [hK, hm]
    generalize (if aseqIntSize a b s x < n then aseqIntSize a b s x else n) = m
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.mul_one, Int.mul_comm (aseqIntSize a b s x) s, Int.mul_comm m s,
      Int.mul_comm (j : Int) s]
    omega

/-- `%aseq_last(n)` の終わり（結果の配列を作り、`%cur` を `last - 幅 * n` にして繰り返し、結果の配列を返す）。 -/
def aseqLastTailE : Expr :=
  .seq (.assign enumR (.arr []))
    (.seq (.assign aseqCurV (.binop .sub (.var aseqLastV) (.binop .mul (aseqAt 3) (.var cmpA))))
      (.seq (.whileLoop (.binop .gt (.var cmpA) (.int 0)) aseqLastBodyE) (.var enumR)))

theorem aseq_last_tail {ms : Methods} {k w m : Nat} {r : Value} {a b s L : Int} {x : Bool} {c : Ctx} {st : St}
    (hself : List.lookup selfKey st.env = some (.ref "Array" w))
    (hw : arrGet st.heap w = some [r, .int a, .int b, .int s, .bool x])
    (hL : st.env.lookup aseqLastV = .int L) (hn : st.env.lookup cmpA = .int m)
    (hfit : ∀ i : Int, 0 ≤ i → i ≤ m → Fits c.mode (L - s * i)) (hsm : Fits c.mode (s * m)) (hm : Fits c.mode m)
    (hfuel : m < c.fuel) :
    ∃ F, denote (table ms k) aseqLastTailE c st = (.ok (.ref "Array" st.heap.length), F) ∧ F.out = st.out ∧
      F.frames = st.frames ∧ F.heap = st.heap ++ [.arr (lastVals L s m)] := by
  have hwl := arrGet_lt hw
  have hf3 : Fits c.mode 3 := fits_of_le (by decide) (by decide)
  simp [aseqLastTailE, denote, rubym, var, assign, arrLit, allocO, aseqAt, selfVal, evalSelf, liftE, denoteArgs_cons,
    denoteArgs_nil, lit_run hf3, hL, Env.lookup_set_of_ne _ _ (show aseqLastV ≠ enumR by decide)]
  have hself2 : ∀ (E : Env) (y : String) (v : Value), y ≠ selfKey → List.lookup selfKey (E.set y v) = List.lookup selfKey E := by
    intro E y v hy
    simp only [Env.set, List.lookup, lookup_filter1, show (selfKey == y) = false by simp [Ne.symm hy], show (selfKey = y) = False by simp [Ne.symm hy], ite_false]
  let S : St := ⟨(st.env.set enumR (.ref "Array" st.heap.length)).set aseqCurV (.int (L - s * m)), st.out,
    st.heap ++ [.arr []], st.frames⟩
  obtain ⟨F, hF, hFo, hFf, hFr, hFh⟩ := aseq_last_loop (ms := ms) (k := k) (st := S) (p := st.heap.length)
    (by simp only [S]; rw [hself2 _ _ _ (by decide), hself2 _ _ _ (by decide), hself])
    (arrGet_append_list hw _) (by simp [S]) hwl hfit hm hfuel (by simp [S, Env.lookup_set_self])
    (by simp only [S]; rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_of_ne _ _ (by decide), hn])
    (by simp only [S]; rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self]) (by simp [S])
  simp only [denote, rubym] at hF
  simp [hself2 _ _ _ (show enumR ≠ selfKey by decide), hself, dispatch_array, arraySendO, arrGet_append_list hw, arrIndex,
    normIndex, binop_int, Env.lookup_set_of_ne _ _ (show cmpA ≠ enumR by decide), hn, evalBinOp_mul hsm]
  simp only [liftE, bindO_ok, evalBinOp_sub (hfit m (by omega) (Int.le_refl _))]
  refine ⟨F, ?_, hFo, hFf, ?_⟩
  · erw [hF]; simp [hFr]
  · rw [hFh]; simp [S, List.set_append_right _ _ (Nat.le_refl _)]

/-- 列の値の添字 `i`（`-1` から長さまで）について、`幅 * i` の大きさは、終わりと始まりの差の大きさと幅の大きさの2倍の和を越えない。 -/
theorem aseq_mul_bound {a b s i : Int} {x : Bool} (hs : s ≠ 0) (hl : ¬ (b - a).fdiv s < 0) (h0 : -1 ≤ i)
    (h1 : i ≤ aseqIntSize a b s x) : (s * i).natAbs ≤ (b - a).natAbs + 2 * s.natAbs := by
  have hN : aseqIntSize a b s x ≤ (b - a).fdiv s + 1 := by unfold aseqIntSize; split <;> (try split) <;> omega
  have hm : (b - a).fdiv s * s = b - a - (b - a).fmod s := by
    have := Int.fmod_add_fdiv_mul (b - a) s; omega
  have hr : ((b - a).fmod s).natAbs < s.natAbs := by
    rcases Int.lt_or_gt_of_ne hs with hn | hp
    · have := (fdiv_bounds_neg (d := b - a) hn).2; omega
    · have := (fdiv_bounds_pos (d := b - a) hp).2; omega
  have hi : i.natAbs ≤ ((b - a).fdiv s).natAbs + 1 := by omega
  have h2 : (s * i).natAbs ≤ s.natAbs * (((b - a).fdiv s).natAbs + 1) := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hi
  have h3 : s.natAbs * ((b - a).fdiv s).natAbs = ((b - a).fdiv s * s).natAbs := by
    rw [Int.natAbs_mul, Nat.mul_comm]
  rw [Nat.mul_add, Nat.mul_one, h3, hm] at h2
  omega

theorem aseqSmall_fits {m : IntMode} {a b s i : Int} {x : Bool} (hsm : AseqSmall m a b s) (hs : s ≠ 0)
    (hl : ¬ (b - a).fdiv s < 0) (h0 : -1 ≤ i) (h1 : i ≤ aseqIntSize a b s x) : Fits m (s * i) ∧ Fits m (a + s * i) := by
  rcases hsm with h | ⟨ha, hb, hs'⟩
  · exact ⟨.inl h, .inl h⟩
  · have := aseq_mul_bound hs hl h0 h1
    constructor <;> apply fits_of_le <;> simp only [int64Min, int64Max] <;> omega

/-- `%aseq_last(n)` の終わりから、呼び出しの結果まで: `%last` が `aseqIntLast`、`n` が長さで頭打ちにした値なら、
結果は `stepVals` の最後の `n` 個の新しい配列。 -/
theorem aseq_last_tail_end {ms : Methods} {k w : Nat} {r : Value} {a b s n : Int} {x : Bool} {c : Ctx} {S st : St}
    (hself : List.lookup selfKey S.env = some (.ref "Array" w))
    (hw : arrGet S.heap w = some [r, .int a, .int b, .int s, .bool x])
    (hL : S.env.lookup aseqLastV = .int (aseqIntLast a b s x))
    (hcn : S.env.lookup cmpA = .int (if aseqIntSize a b s x < n then aseqIntSize a b s x else n))
    (hs : s ≠ 0) (hl : ¬ (b - a).fdiv s < 0) (hn : 0 ≤ n) (hsm : AseqSmall c.mode a b s)
    (hfuel : (aseqIntSize a b s x).toNat < c.fuel) (hh : S.heap = st.heap) (ho : S.out = st.out) :
    (match catchRetO (denote (table ms k) aseqLastTailE c S) with
      | (Except.ok v, st2) =>
        ((Except.ok v, { env := st.env, out := st2.out, heap := st2.heap, frames := st.frames }) : Outcome Value)
      | (Except.error e, st2) =>
        (Except.error e, excFix (fun s => { env := st.env, out := s.out, heap := s.heap, frames := st.frames }) e st2)) =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr ((stepVals a b x s).drop ((aseqIntSize a b s x).toNat - n.toNat))] }) := by
  have h0 := aseqIntSize_nonneg a b s x
  generalize hM : (if aseqIntSize a b s x < n then aseqIntSize a b s x else n) = M at hcn
  have hM0 : 0 ≤ M := by rw [← hM]; split <;> omega
  have hMN : M ≤ aseqIntSize a b s x := by rw [← hM]; split <;> omega
  have hLe := aseqIntLast_eq (x := x) hl
  have hfit : ∀ i : Int, 0 ≤ i → i ≤ (M.toNat : Int) → Fits c.mode (aseqIntLast a b s x - s * i) := by
    intro i hi0 hi1
    have := (aseqSmall_fits (x := x) (i := aseqIntSize a b s x - 1 - i) hsm hs hl (by omega) (by omega)).2
    rw [hLe, show a + s * (aseqIntSize a b s x - 1) - s * i = a + s * (aseqIntSize a b s x - 1 - i) by
      rw [Int.mul_sub s _ i]; omega]
    exact this
  have hsM : Fits c.mode (s * M) := (aseqSmall_fits (x := x) (i := M) hsm hs hl (by omega) hMN).1
  have hMf : Fits c.mode M := by
    rcases hsm with h | ⟨ha, hb', hs'⟩
    · exact .inl h
    · have hb := aseq_mul_bound (x := x) (i := M) hs hl (by omega) hMN
      have hb2 := abs_le_mul_abs (l := M) hs
      rw [Int.mul_comm] at hb2
      exact fits_of_le (by simp only [int64Min]; omega) (by simp only [int64Max]; omega)
  have hMt : ((M.toNat : Nat) : Int) = M := by omega
  obtain ⟨F, hF, hFo, hFf, hFh⟩ := aseq_last_tail (ms := ms) (k := k) (m := M.toNat) hself hw hL
    (by rw [hcn, hMt]) hfit (by rwa [hMt]) (by rwa [hMt]) (by omega)
  rw [hF]
  simp [catchRetO, hFo, ho, hFh, hh, ← hM, lastVals_eq_drop hl hn]

theorem arr_aseq_last_n {ms : Methods} {k w : Nat} {r : Value} {a b s n : Int} {x : Bool} {c : Ctx} {st : St}
    (hms : NoDef ms "Array#%aseq_last") (hw : arrGet st.heap w = some [r, .int a, .int b, .int s, .bool x])
    (hs : s ≠ 0) (hsm : AseqSmall c.mode a b s) (hn : 0 ≤ n) (hfuel : (aseqIntSize a b s x).toNat < c.fuel)
    (hnl : n ≤ 9223372036854775807 := by omega) :
    table ms (k + 1) "Array#%aseq_last" [.ref "Array" w, .int n] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr ((stepVals a b x s).drop ((aseqIntSize a b s x).toNat - n.toNat))] }) := by
  have hfit : AseqFits c.mode a b s := by
    rcases hsm with h | ⟨h1, h2, h3⟩
    · rw [h]; exact aseqFits_cruby a b s
    · exact aseqFits_of_bounds hs h1 h2 h3
  obtain ⟨h1, h2, h3⟩ := hms
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hfit
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrAseqLast, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : aseqLastE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp only [aseqLastE]
  rw [show (Expr.seq (.assign enumR (.arr []))
    (.seq (.assign aseqCurV (.binop .sub (.var aseqLastV) (.binop .mul (aseqAt 3) (.var cmpA))))
      (.seq (.whileLoop (.binop .gt (.var cmpA) (.int 0))
          (.seq (.assign aseqCurV (.binop .add (.var aseqCurV) (aseqAt 3)))
            (.seq (enumPushE enumR (.var aseqCurV)) (.assign cmpA (.binop .sub (.var cmpA) (.int 1))))))
        (.var enumR)))) = aseqLastTailE from rfl]
  by_cases hl : (b - a).fdiv s < 0
  · have hN : aseqIntSize a b s x = 0 := by simp [aseqIntSize, hl]
    simp [aseqAllIntE, aseqLen1E, aseqAt, denote, rubym, selfVal, evalSelf, liftE,
      List.lookup, selfKey, denoteArgs_cons, denoteArgs_nil, dispatch_array, arraySendO, hw, arrIndex, normIndex,
      var, assign, evalBinOp_sub f1, evalBinOp_div hs f2, Env.set, aseqLenV, enumU, hl, arrLit, allocO, catchRetO, cmpA,
      Env.lookup, Value.truthy, isAVH, isAV, Value.className, classAncestors, objectTail, reservedClassNames]
    rw [hN]; omega
  · simp [aseqAllIntE, aseqLen1E, aseqAt, denote, rubym, selfVal, evalSelf, liftE,
      List.lookup, selfKey, denoteArgs_cons, denoteArgs_nil, dispatch_array, arraySendO, hw, arrIndex, normIndex, isAVH, isAV,
      Value.className, classAncestors, objectTail, reservedClassNames, var, assign, evalBinOp_sub f1, evalBinOp_div hs f2,
      Env.set, aseqLenV, aseqLastV, aseqAdjV, enumU, cmpA, evalBinOp_mul f3, evalBinOp_add f4, evalBinOp_sub f6, hl,
      evalBinOp_add f5]
    cases x <;> by_cases hadj : a + s * (b - a).fdiv s = b <;> by_cases hc1 : (b - a).fdiv s < n <;>
      by_cases hc2 : (b - a).fdiv s + 1 < n <;>
      simp only [hadj, hc1, hc2, ite_true, ite_false, Bool.false_eq_true, show ¬ n < 0 by omega,
        show ¬ 9223372036854775807 < n by omega, show ¬ (b - a).fdiv s + 1 < 0 by omega]
    all_goals first
      | (exfalso; omega)
      | (apply aseq_last_tail_end (hs := hs) (hl := hl) (hn := hn) (hsm := hsm) (hfuel := hfuel) (st := st) (r := r) (w := w) <;>
          first | rfl | simp [Env.lookup, List.lookup, cmpA, aseqLastV, hw, aseqIntLast, aseqIntSize, hl, hadj, hc1, hc2] | skip)

end SpinelSem

namespace SpinelSem

/-- **ArithmeticSequence の `last(n)`**（Integer の列、`n ≥ 0`）: `stepVals` の最後の `n` 個（`n` が長さより大きければ全部）の
新しい配列を返す。 -/
theorem enumr_aseq_last_n {ms : Methods} {k a w : Nat} {fs : List (String × Value)} {r : Value} {a' b s n : Int} {x : Bool}
    {c : Ctx} {st : St}
    (hms : NoDef ms "Enumerator#last") (hms1 : NoDef ms "Array#%aseq_last")
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet st.heap w = some [r, .int a', .int b, .int s, .bool x]) (hs : s ≠ 0) (hsm : AseqSmall c.mode a' b s)
    (hn : 0 ≤ n) (hfuel : (aseqIntSize a' b s x).toNat < c.fuel)
    (hnl : n ≤ 9223372036854775807 := by omega) :
    table ms (k + 2) "Enumerator#last" [.ref "Enumerator" a, .int n] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr ((stepVals a' b x s).drop ((aseqIntSize a' b s x).toNat - n.toNat))] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrLast, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrLastE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [enumrLastE, aseqOrE, aseqP, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hmeth, hrecv, List.lookup,
    denoteArgs_nil, denoteArgs_cons, var, cmpA, enumU,
    show Env.lookup [("self", Value.ref "Enumerator" a), ("%a", Value.int n)] "%u" = .nil from rfl,
    show Env.lookup [("self", Value.ref "Enumerator" a), ("%a", Value.int n)] "%a" = .int n from rfl]
  simp [dispatch, dispatchO, show enumFallback "Array" "%aseq_last" false = true from by decide, methodKey]
  have e := arr_aseq_last_n (k := k)
    (st := ⟨[("self", Value.ref "Enumerator" a), ("%a", Value.int n)], st.out, st.heap, st.frames⟩) hms1 hw hs hsm hn hfuel
  rw [e]
  simp [catchRetO]

end SpinelSem

namespace SpinelSem

/-- **ArithmeticSequence の `map`（値ごとの前提）**: `enumr_aseq_map` と同じだが、ブロックの振る舞いは列の値についてだけ求める
（`x * 10` のように、Spinel モードでは値の大きさによってあふれうるブロックに使う）。`enumr_aseq_map` はこの系。 -/
theorem enumr_aseq_map_mem {ms : Methods} {k a w : Nat} {fs : List (String × Value)} {r : Value}
    {a' b s : Int} {x : Bool} {c : Ctx} {h : Heap} {g : Value → Value}
    (hms : NoDef ms "Enumerator#map&") (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%aseq_y&")
    (ha : a < h.length) (hwl : w < h.length)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet h w = some [r, .int a', .int b, .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b x) (hs : s ≠ 0)
    (hfuel : (stepVals a' b x s).length < c.fuel) (Y : Blk)
    (hY : ∀ v ∈ stepVals a' b x s, ∀ (s : St), Y [v] s = (.ok (g v), s)) (st : St) (hst : st.heap = h) :
    ∃ s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ arrGet s'.heap h.length = some ((stepVals a' b x s).map g) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hpack := chunkYieldsW_of_packStopsW (enumr_aseq_packW (W := (· = h.length)) (k := k) hms0 hms1 (by omega) (by omega)
    (fieldsGet_append_list hf [.arr []]) hrecv hmeth (arrGet_append_list hw [.arr []]) hr hs hfuel)
  obtain ⟨vs, s', hrun, he, hvl, hva, hu, hJ⟩ := enumr_map_yieldsW hms (ValsOther.of_meth hf hmeth) hpack Y st
    (fun i vs t => vs = ((stepVals a' b x s).take i).map g ∧ t.out = st.out) hst
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) ⟨rfl, rfl⟩
    (fun i hi vs t v ⟨hJ, ho⟩ _ _ hv => by
      obtain ⟨hi', rfl⟩ := hv
      refine ⟨_, t, hY _ (List.getElem_mem hi') t, rfl, ⟨[], by simp⟩, ?_, ho⟩
      rw [hJ, List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.map_append]; rfl)
  refine ⟨s', hrun, he, hJ.2, ?_, hu⟩
  rw [hva, hJ.1, List.take_of_length_le (Nat.le_refl _)]

end SpinelSem
