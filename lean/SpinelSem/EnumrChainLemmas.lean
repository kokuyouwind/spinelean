import SpinelSem.EnumrSizeLemmas

/-!
# Enumerator を受け手にした、ブロックなしの Enumerable の呼び出し

docs/decisions/2026-12-07-enumerator-chain.md。Enumerator の Enumerable の本体のうちブロックの要るもの（`enumrWrapNames`）は、
組み込みのクラスと同じくブロックなしなら Enumerator を返す（`3.times.each_slice(2)`・`xs.each.map` など）。
-/

namespace SpinelSem

/-! ## ブロックなしの `e.each_slice(n)`・`e.each_cons(n)` が作る Enumerator -/

theorem builtinEnumTarget_enumrEachSliceNB : ∃ E, builtinEnumTarget? "Enumerator#each_slice" =
    some (enumMethod "Enumerator" "each_slice" [cmpA] [] (.seq (.assign "%mixed" .nil) (enumSizeArgE "each_slice" "invalid slice size"
      (.ite .blockGiven E (enumrNewE "each_slice" (.var cmpA))))), false) ∧ E.hasProcRet = false :=
  ⟨_, by with_unfolding_all rfl, by with_unfolding_all decide⟩
theorem builtinEnumTarget_enumrEachConsNB : ∃ E, builtinEnumTarget? "Enumerator#each_cons" =
    some (enumMethod "Enumerator" "each_cons" [cmpA] [] (.seq (.assign "%mixed" .nil) (enumSizeArgE "each_cons" "invalid size"
      (.ite .blockGiven E (enumrNewE "each_cons" (.var cmpA))))), false) ∧ E.hasProcRet = false :=
  ⟨_, by with_unfolding_all rfl, by with_unfolding_all decide⟩

/-- **ブロックなしの `e.each_slice(n)`・`e.each_cons(n)`**（`e` は Enumerator、`0 < n < 2^62`）は、ヒープの末尾に、受け手 `e` と
そのメソッドと `n` を覚えた Enumerator を作る。 -/
theorem enumr_size_arg_enumr {ms : Methods} {k b : Nat} {c : Ctx} {st : St} {f msg : String} {E : Expr} {n : Int}
    (hms : EnumrFree ms) (hr : NoDef ms (methodKey "Enumerator" f))
    (ht : builtinEnumTarget? (methodKey "Enumerator" f) =
      some (enumMethod "Enumerator" f [cmpA] [] (.seq (.assign "%mixed" .nil) (enumSizeArgE f msg (.ite .blockGiven E (enumrNewE f (.var cmpA))))), false))
    (hE : E.hasProcRet = false) (hn : 0 < n) (hn' : n < 2 ^ 62) (hf : f ∈ ["each_slice", "each_cons"]) :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Enumerator" b) f [.int n] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .ref "Enumerator" b ∧
      Env.lookup fs enumrMeth = .sym f ∧ Env.lookup fs enumrArg = .int n ∧
      Env.lookup fs enumrPos = .nil ∧ Env.lookup fs enumrDone = .nil ∧ Env.lookup fs enumrHasPeek = .nil ∧ Env.lookup fs enumrUnsized = .nil := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hpr : (Expr.seq (.assign "%mixed" .nil) (enumSizeArgE f msg (.ite .blockGiven E (enumrNewE f (.var cmpA))))).hasProcRet = false := by
    simp [enumSizeArgE, numNotIntE, outOfModelE, Expr.hasProcRet, Expr.hasProcRetList, hE, enumrNewE, argErrE]
  have hlt : ¬ (4611686018427387904 : Int) ≤ n := by omega
  have hle : ¬ n ≤ 0 := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> rw [dispatch_ref _ _ (by decide) (by decide) (by decide)] <;>
  rw [table_succ] <;>
  simp [invokeO, h1, h2, h3, procCallName, ht, invokeBuiltinO, invokeDefO, enumMethod] <;>
  simp only [hpr, withHomeO_false] <;>
  simp [hlt, hle, assign, Env.set, enumSizeArgE, numNotIntE, argErrE, enumrNewE, denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey,
    denoteArgs_cons, denoteArgs_nil, newObj, ctorName, methodKey, symLit, cmpA, var, isAVH, isAV, Value.className,
    classAncestors, objectTail, reservedClassNames, evalBinOp_le, Env.lookup] <;>
  simp only [table_succ] <;>
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM] <;>
  (have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
   simp only [hpr2, withHomeO_false]) <;>
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup, catchRetO,
    enumrPos, enumrDone, enumrHasPeek, enumrUnsized]

/-- `enumr_each_slice_enumr` に、作った Enumerator には `to_enum` の大きさの印がないことを足した形。 -/
theorem enumr_each_slice_enumr_sized {ms : Methods} {k b : Nat} {c : Ctx} {st : St} {n : Int}
    (hms : EnumrFree ms) (hr : NoDef ms "Enumerator#each_slice") (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Enumerator" b) "each_slice" [.int n] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .ref "Enumerator" b ∧
      Env.lookup fs enumrMeth = .sym "each_slice" ∧ Env.lookup fs enumrArg = .int n ∧
      Env.lookup fs enumrPos = .nil ∧ Env.lookup fs enumrDone = .nil ∧ Env.lookup fs enumrHasPeek = .nil ∧ Env.lookup fs enumrUnsized = .nil := by
  obtain ⟨E, ht, hE⟩ := builtinEnumTarget_enumrEachSliceNB
  exact enumr_size_arg_enumr hms hr ht hE hn hn' (by simp)

theorem enumr_each_slice_enumr {ms : Methods} {k b : Nat} {c : Ctx} {st : St} {n : Int}
    (hms : EnumrFree ms) (hr : NoDef ms "Enumerator#each_slice") (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Enumerator" b) "each_slice" [.int n] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .ref "Enumerator" b ∧
      Env.lookup fs enumrMeth = .sym "each_slice" ∧ Env.lookup fs enumrArg = .int n ∧
      Env.lookup fs enumrPos = .nil ∧ Env.lookup fs enumrDone = .nil ∧ Env.lookup fs enumrHasPeek = .nil := by
  obtain ⟨fs, h0, h1, h2, h3, h4, h5, h6, h7, -⟩ := enumr_each_slice_enumr_sized hms hr hn hn'
  exact ⟨fs, h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- `enumr_each_cons_enumr` に、作った Enumerator には `to_enum` の大きさの印がないことを足した形。 -/
theorem enumr_each_cons_enumr_sized {ms : Methods} {k b : Nat} {c : Ctx} {st : St} {n : Int}
    (hms : EnumrFree ms) (hr : NoDef ms "Enumerator#each_cons") (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Enumerator" b) "each_cons" [.int n] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .ref "Enumerator" b ∧
      Env.lookup fs enumrMeth = .sym "each_cons" ∧ Env.lookup fs enumrArg = .int n ∧
      Env.lookup fs enumrPos = .nil ∧ Env.lookup fs enumrDone = .nil ∧ Env.lookup fs enumrHasPeek = .nil ∧ Env.lookup fs enumrUnsized = .nil := by
  obtain ⟨E, ht, hE⟩ := builtinEnumTarget_enumrEachConsNB
  exact enumr_size_arg_enumr hms hr ht hE hn hn' (by simp)

theorem enumr_each_cons_enumr {ms : Methods} {k b : Nat} {c : Ctx} {st : St} {n : Int}
    (hms : EnumrFree ms) (hr : NoDef ms "Enumerator#each_cons") (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Enumerator" b) "each_cons" [.int n] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .ref "Enumerator" b ∧
      Env.lookup fs enumrMeth = .sym "each_cons" ∧ Env.lookup fs enumrArg = .int n ∧
      Env.lookup fs enumrPos = .nil ∧ Env.lookup fs enumrDone = .nil ∧ Env.lookup fs enumrHasPeek = .nil := by
  obtain ⟨fs, h0, h1, h2, h3, h4, h5, h6, h7, -⟩ := enumr_each_cons_enumr_sized hms hr hn hn'
  exact ⟨fs, h0, h1, h2, h3, h4, h5, h6, h7⟩

/-! ## Enumerator を受け手にした `each_slice(n)`・`each_cons(n)` の Enumerator の `size` -/

/-- 受け手が Enumerator のとき、受け手の数 `enumrRecvSizeE` は受け手の `size`。 -/
theorem enumrRecvSizeE_enumr {ms : Methods} {k a r : Nat} {fs : List (String × Value)} {c : Ctx} {st : St}
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" r) :
    denote (table ms (k + 1)) enumrRecvSizeE c (enumrSizeSt a st) =
      table ms (k + 1) "Enumerator#size" [.ref "Enumerator" r] c (enumrSizeSt a st) := by
  simp [enumrRecvSizeE, classAncestorsH_enumerator, denote, rubym, ivar, ivarO, curRef, enumrSizeSt, selfKey, ctorKey, List.lookup, hf, hrecv, isAVH,
    isAV, Value.className, classAncestors, objectTail, reservedClassNames, denoteArgs_nil, dispatch, dispatchO, methodKey,
    allocName]

/-- **Enumerator を受け手にした `each_slice(n)` の Enumerator の `size`**: 受け手の Enumerator の `size` が `m` なら、`m` を `n` で割って
切り上げた数（`(m + (n - 1)).fdiv n`）。受け手の `size` は出力とヒープを変えないとする。Spinel モードでは途中の値が int64 に収まる前提。 -/
theorem enumr_slice_size_enumr {ms : Methods} {k a r : Nat} {fs : List (String × Value)} {m n : Int}
    {c : Ctx} {st : St} (hms : NoDef ms "Enumerator#size")
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" r)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hrs : table ms (k + 1) "Enumerator#size" [.ref "Enumerator" r] c (enumrSizeSt a st) =
      (.ok (.int m), enumrSizeSt a st)) (hn : 0 < n)
    (f1 : Fits c.mode (n - 1)) (f2 : Fits c.mode (m + (n - 1))) (f3 : Fits c.mode ((m + (n - 1)).fdiv n))
    (hu : Env.lookup fs enumrUnsized = .nil) :
    table ms (k + 2) "Enumerator#size" [.ref "Enumerator" a] c st = (.ok (.int ((m + (n - 1)).fdiv n)), st) := by
  have hsel : caseSelect c.mode (.sym "each_slice") enumrSizePats = .ok 5 := by cases c.mode <;> rfl
  have hb : ∃ S, denote (table ms (k + 1)) enumrPlainSizeE c (enumrSizeSt a st) =
      (.ok (.int ((m + (n - 1)).fdiv n)), S) ∧ S.out = st.out ∧ S.heap = st.heap := by
    rw [enumrPlainSizeE_eq]
    simp [denote, rubym, ivar, ivarO, curRef, enumrSizeSt, selfKey, ctorKey, List.lookup, hf, hmeth]
    simp only [hsel, caseO, pickM_enumrSizeBodies _ 5 (by decide), enumrSizeBodies_5]
    simp only [denote, rubym, assign]
    have hr' := enumrRecvSizeE_enumr (ms := ms) (k := k) (c := c) hf hrecv
    simp only [enumrSizeSt] at hr' hrs
    erw [hr', hrs]
    simp [enumrSliceSizeE, denote, rubym, ivar, ivarO, curRef, selfKey, ctorKey, List.lookup, hf, harg, enumS, isAVH, isAV,
      Value.className, classAncestors, objectTail, reservedClassNames, var, Env.set,
      evalBinOp_sub f1, evalBinOp_add f2, evalBinOp_div (Int.ne_of_gt hn) f3]
  obtain ⟨S, hb, ho, hh⟩ := hb
  rw [enumr_size_plain hms hf hmeth (by decide) hu hb, ho, hh]

/-- **Enumerator を受け手にした `each_cons(n)` の Enumerator の `size`**: 受け手の Enumerator の `size` が `m` なら、`m + 1 - n` を
0 で押さえた数。 -/
theorem enumr_cons_size_enumr {ms : Methods} {k a r : Nat} {fs : List (String × Value)} {m n : Int}
    {c : Ctx} {st : St} (hms : NoDef ms "Enumerator#size")
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" r)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hrs : table ms (k + 1) "Enumerator#size" [.ref "Enumerator" r] c (enumrSizeSt a st) =
      (.ok (.int m), enumrSizeSt a st))
    (f1 : Fits c.mode (1 - n)) (f2 : Fits c.mode (m + (1 - n)))
    (hu : Env.lookup fs enumrUnsized = .nil) :
    table ms (k + 2) "Enumerator#size" [.ref "Enumerator" a] c st = (.ok (.int (max (m + (1 - n)) 0)), st) := by
  have hsel : caseSelect c.mode (.sym "each_cons") enumrSizePats = .ok 6 := by cases c.mode <;> rfl
  have hb : ∃ S, denote (table ms (k + 1)) enumrPlainSizeE c (enumrSizeSt a st) =
      (.ok (.int (max (m + (1 - n)) 0)), S) ∧ S.out = st.out ∧ S.heap = st.heap := by
    rw [enumrPlainSizeE_eq]
    simp [denote, rubym, ivar, ivarO, curRef, enumrSizeSt, selfKey, ctorKey, List.lookup, hf, hmeth]
    simp only [hsel, caseO, pickM_enumrSizeBodies _ 6 (by decide), enumrSizeBodies_6]
    simp only [denote, rubym, assign]
    have hr' := enumrRecvSizeE_enumr (ms := ms) (k := k) (c := c) hf hrecv
    simp only [enumrSizeSt] at hr' hrs
    erw [hr', hrs]
    simp [enumrConsSizeE, denote, rubym, ivar, ivarO, curRef, selfKey, ctorKey, List.lookup, hf, harg, enumS, enumR, isAVH,
      isAV, Value.className, classAncestors, objectTail, reservedClassNames, var, Env.set,
      evalBinOp_sub f1, evalBinOp_add f2, evalBinOp_lt]
    by_cases h : m + (1 - n) < 0
    · simp [h]; exact ⟨_, ⟨by omega, rfl⟩, rfl, rfl⟩
    · simp [h]; exact ⟨_, ⟨by omega, rfl⟩, rfl, rfl⟩
  obtain ⟨S, hb, ho, hh⟩ := hb
  rw [enumr_size_plain hms hf hmeth (by decide) hu hb, ho, hh]

end SpinelSem
