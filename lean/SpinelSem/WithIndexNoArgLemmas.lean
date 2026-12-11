import SpinelSem.WithIndexLemmas

/-!
# 引数を省いた `with_index`（ブロックなし）の Enumerator

docs/decisions/2026-12-11-hash-ewi-rewrite.md。

- `with_index_enumr_noarg`: `e.with_index`（引数なし）は、`e.with_index(0)`（`with_index_enumr`）・`e.each_with_index`
  （`each_with_index_enumr`）と同じ状態の Enumerator をヒープの末尾に作る（省いた引数の既定値は 0）
-/

namespace SpinelSem

/-- **`e.with_index`（引数なし・ブロックなし）は、ヒープの末尾に、`e` の `with_index` を添字 0 で覚えた Enumerator を作る**
（位置 0）。`with_index_enumr` の `off = 0` と同じ状態。 -/
theorem with_index_enumr_noarg {ms : Methods} {k b : Nat} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Enumerator#with_index") :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Enumerator" b) "with_index" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      EnumSt (st.heap ++ [.fields fs]) st.heap.length (.ref "Enumerator" b) (.sym "with_index") (.int 0) 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_withIndexNB, invokeBuiltinO, invokeDefO, enumMethod,
    MethodDef.optOk, MethodDef.withDefaults, defaultsPrefix]
  have hpr2 : ((Expr.assign cmpA enumOptU).seq
      (enumrWithIndexE ((Expr.var enumU).ite (Expr.int 0) (Expr.var cmpA)))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [enumrWithIndexE, denote, rubym, selfKey, cmpA, enumU, enumOptU, blockGivenM, blockMarker, isAM]
  simp [enumI, Env.set, List.lookup, List.filter, denoteArgs_nil, denoteArgs_cons, newObj, ctorName, methodKey]
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, var, Env.lookup, symLit]
  simp only [table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr3 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr3, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨_, fieldsGet_append_self _ _, ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, Value.truthy]

end SpinelSem
