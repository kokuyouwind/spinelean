import SpinelSem.EnumrSizeLemmas

/-!
# Integer の Range の `size`

docs/decisions/2026-12-07-int-range-size.md。端がどちらも Integer の Range の `size`（CRuby の `range_size`）は要素の数
`rangeSize a b x` で、`count` と同じ。Range の Enumerator の `size`（`enumrRecvSizeE`）も受け手の `size` をそのまま呼ぶ。
-/

namespace SpinelSem

instance instEnumBuiltinRangeSize : EnumBuiltin "Range" "size" false := ⟨by decide, by decide⟩

/-- `(a..b).size`（`a...b` も）は `count` と同じ `rangeCountE`。 -/
theorem evalSend_range_size (m : IntMode) (a b : Int) (x : Bool) :
    evalSend m (.range a b x) "size" [] = rangeCountE m a b x := rfl

/-- 要素の数がモードに収まれば、`rangeCountE` は要素の数。 -/
theorem rangeCountE_ok {m : IntMode} {a b : Int} {x : Bool} (h : Fits m (rangeSize a b x)) :
    rangeCountE m a b x = .ok (.int (rangeSize a b x)) := by
  rcases h with h | ⟨h0, h1⟩
  · subst h; rw [rangeCountE]; split <;> rfl
  · simp [rangeCountE, inInt64, h0, h1]

/-- 要素の数は、最後の要素（端を含まなければ `b - 1`）から `a` を引いて 1 を足し、0 で押さえた数。 -/
theorem rangeSize_eq (a b : Int) (x : Bool) : rangeSize a b x = max ((if x then b - 1 else b) - a + 1) 0 := by
  unfold rangeSize
  cases x <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split <;> omega

/-- **`(a..b).size`**（`a...b` も）: 要素の数がモードに収まれば、要素の数を返し、状態を変えない。 -/
theorem dispatch_range_size (call : Callee) (a b : Int) (x : Bool) (c : Ctx) (st : St) (h : Fits c.mode (rangeSize a b x)) :
    dispatch call (.range a b x) "size" [] c st = (.ok (.int (rangeSize a b x)), st) := by
  rw [dispatch_range call a b x "size" [], evalSend_range_size, rangeCountE_ok h]
  rfl

/-! ## Range の Enumerator の `size` -/

/-- 受け手が Range のとき、受け手の数 `enumrRecvSizeE` は Range の `size`。 -/
theorem enumrRecvSizeE_range {ms : Methods} {k a : Nat} {fs : List (String × Value)} {lo up : Int} {x : Bool}
    {c : Ctx} {st : St} (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hfit : Fits c.mode (rangeSize lo up x)) :
    denote (table ms (k + 1)) enumrRecvSizeE c (enumrSizeSt a st) = (.ok (.int (rangeSize lo up x)), enumrSizeSt a st) := by
  simp [enumrRecvSizeE, classAncestorsH_range, denote, rubym, ivar, ivarO, curRef, enumrSizeSt, selfKey, ctorKey, List.lookup, hf, hrecv, isAVH,
    isAV, Value.className, classAncestors, objectTail, reservedClassNames, denoteArgs_nil]
  exact dispatch_range_size _ lo up x c _ hfit

/-- **Range の `each`・`map`・`select` などの Enumerator の `size`**: 受け手の Range の要素の数。 -/
theorem enumr_size_range {ms : Methods} {k a : Nat} {fs : List (String × Value)} {f : String} {lo up : Int} {x : Bool}
    {c : Ctx} {st : St} (hms : NoDef ms "Enumerator#size")
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym f) (hfa : f ≠ aseqName) (hu : Env.lookup fs enumrUnsized = .nil)
    (hsel : caseSelect c.mode (.sym f) enumrSizePats = .ok 9) (hfit : Fits c.mode (rangeSize lo up x)) :
    table ms (k + 2) "Enumerator#size" [.ref "Enumerator" a] c st = (.ok (.int (rangeSize lo up x)), st) := by
  have hb : denote (table ms (k + 1)) enumrPlainSizeE c (enumrSizeSt a st) =
      (.ok (.int (rangeSize lo up x)), enumrSizeSt a st) := by
    rw [enumrPlainSizeE_eq]
    simp [denote, rubym, ivar, ivarO, curRef, enumrSizeSt, selfKey, ctorKey, List.lookup, hf, hmeth]
    simp only [hsel, caseO, pickM_enumrSizeBodies _ 9 (by decide), enumrSizeBodies_9]
    have hr' := enumrRecvSizeE_range (ms := ms) (k := k) hf hrecv hfit
    simp only [enumrSizeSt] at hr'
    exact hr'
  rw [enumr_size_plain hms hf hmeth hfa hu hb]
  simp [enumrSizeSt]

/-! ## ブロックなしの `(lo..up).each_slice(n)` が作る Enumerator -/

theorem builtinEnumTarget_rangeEachSlice : ∃ E, builtinEnumTarget? "Range#each_slice" =
    some (enumMethod "Range" "each_slice" [cmpA] [] (enumSizeArgE "each_slice" "invalid slice size"
      (.ite .blockGiven E (enumrNewE "each_slice" (.var cmpA)))), false) ∧ E.hasProcRet = false :=
  ⟨_, by with_unfolding_all rfl, by with_unfolding_all decide⟩

/-- `range_each_slice_enumr` に、作った Enumerator には `to_enum` の大きさの印がないことを足した形。 -/
theorem range_each_slice_enumr_sized {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {c : Ctx} {st : St} {n : Int}
    (hms : EnumrFree ms) (hr : NoDef ms "Range#each_slice") (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ∃ fs, dispatch (table ms (k + 2)) (.range lo up x) "each_slice" [.int n] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .range lo up x ∧
      Env.lookup fs enumrMeth = .sym "each_slice" ∧ Env.lookup fs enumrArg = .int n ∧ Env.lookup fs enumrUnsized = .nil := by
  obtain ⟨E, ht, hE⟩ := builtinEnumTarget_rangeEachSlice
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hpr : (enumSizeArgE "each_slice" "invalid slice size" (.ite .blockGiven E (enumrNewE "each_slice" (.var cmpA)))).hasProcRet
      = false := by
    simp [enumSizeArgE, numNotIntE, outOfModelE, Expr.hasProcRet, Expr.hasProcRetList, hE, enumrNewE, argErrE]
  have hlt : ¬ (4611686018427387904 : Int) ≤ n := by omega
  have hle : ¬ n ≤ 0 := by omega
  have hfb : enumFallback "Range" "each_slice" false = true := by decide
  simp [dispatch, dispatchO, hfb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, ht, invokeBuiltinO, invokeDefO, enumMethod]
  simp only [hpr, withHomeO_false]
  simp [hlt, hle, enumSizeArgE, numNotIntE, argErrE, enumrNewE, denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey,
    denoteArgs_cons, denoteArgs_nil, newObj, ctorName, methodKey, symLit, cmpA, var, isAVH, isAV, Value.className,
    classAncestors, objectTail, reservedClassNames, evalBinOp_le, Env.lookup]
  simp only [table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, enumrUnsized, Env.lookup, catchRetO]

/-- **ブロックなしの `(lo..up).each_slice(n)`**（`0 < n < 2^62`）は、ヒープの末尾に、受け手の Range と `each_slice` と `n` を覚えた
Enumerator を作る。 -/
theorem range_each_slice_enumr {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {c : Ctx} {st : St} {n : Int}
    (hms : EnumrFree ms) (hr : NoDef ms "Range#each_slice") (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ∃ fs, dispatch (table ms (k + 2)) (.range lo up x) "each_slice" [.int n] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .range lo up x ∧
      Env.lookup fs enumrMeth = .sym "each_slice" ∧ Env.lookup fs enumrArg = .int n := by
  obtain ⟨fs, h0, h1, h2, h3, h4, -⟩ := range_each_slice_enumr_sized hms hr hn hn'
  exact ⟨fs, h0, h1, h2, h3, h4⟩

/-- **Range を受け手にした `each_slice(n)` の Enumerator の `size`**: 要素の数を `n` で割って切り上げた数。Spinel モードでは途中の値が
int64 に収まる前提。 -/
theorem enumr_slice_size_range {ms : Methods} {k a : Nat} {fs : List (String × Value)} {lo up n : Int} {x : Bool}
    {c : Ctx} {st : St} (hms : NoDef ms "Enumerator#size")
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n) (hn : 0 < n)
    (f0 : Fits c.mode (rangeSize lo up x)) (f1 : Fits c.mode (n - 1)) (f2 : Fits c.mode (rangeSize lo up x + (n - 1)))
    (f3 : Fits c.mode ((rangeSize lo up x + (n - 1)).fdiv n))
    (hu : Env.lookup fs enumrUnsized = .nil) :
    table ms (k + 2) "Enumerator#size" [.ref "Enumerator" a] c st =
      (.ok (.int ((rangeSize lo up x + (n - 1)).fdiv n)), st) := by
  have hsel : caseSelect c.mode (.sym "each_slice") enumrSizePats = .ok 5 := by cases c.mode <;> rfl
  have hb : ∃ S, denote (table ms (k + 1)) enumrPlainSizeE c (enumrSizeSt a st) =
      (.ok (.int ((rangeSize lo up x + (n - 1)).fdiv n)), S) ∧ S.out = st.out ∧ S.heap = st.heap := by
    rw [enumrPlainSizeE_eq]
    simp [denote, rubym, ivar, ivarO, curRef, enumrSizeSt, selfKey, ctorKey, List.lookup, hf, hmeth]
    simp only [hsel, caseO, pickM_enumrSizeBodies _ 5 (by decide), enumrSizeBodies_5]
    simp only [denote, rubym, assign]
    have hr' := enumrRecvSizeE_range (ms := ms) (k := k) hf hrecv f0
    simp only [enumrSizeSt] at hr'
    erw [hr']
    simp [enumrSliceSizeE, denote, rubym, ivar, ivarO, curRef, selfKey, ctorKey, List.lookup, hf, harg, enumS, isAVH, isAV,
      Value.className, classAncestors, objectTail, reservedClassNames, var, Env.set,
      evalBinOp_sub f1, evalBinOp_add f2, evalBinOp_div (Int.ne_of_gt hn) f3]
  obtain ⟨S, hb, ho, hh⟩ := hb
  rw [enumr_size_plain hms hf hmeth (by decide) hu hb, ho, hh]

end SpinelSem
