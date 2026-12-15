import SpinelSem.ChunkEachLemmas

/-!
# Enumerator::Lazy の段と `min_by(n).to_a`（内部の配列のメソッド）

docs/decisions/2026-12-15-enumerator-lazy.md。`harness/ast.rb` は `xs.lazy` を `[xs, nil, nil].%lazy_e` に、段を足す
`l.map { }` などを `[l, :map, pr].%lazy_e` に、`x.min_by(n).to_a` を `[x, n, nil].%by_n_to_a` に読む。このファイルは、
それらが組み込みの Enumerable の表で Array のメソッドとして引けることと、`lazy` の元が配列なら、`%lazy_e` がその内部の配列の
`%lazy_y` を覚えた Enumerator を作ることを示す。
-/

namespace SpinelSem

theorem builtinEnumTarget_arrLazyE :
    builtinEnumTarget? "Array#%lazy_e" = some (enumMethod "Array" lazyEName [] [] lazyEE, false) := by
  with_unfolding_all rfl

theorem builtinEnumTarget_arrLazyY :
    builtinEnumTarget? (blockName "Array#%lazy_y") = some (enumMethod "Array" lazyYName [] [] (lazyYE false), true) := by
  with_unfolding_all rfl

theorem builtinEnumTarget_arrByNToA :
    builtinEnumTarget? "Array#%by_n_to_a" = some (enumMethod "Array" byNToAName [] [] byNToAE, false) := by
  with_unfolding_all rfl

/-- **`xs.lazy`**（`[xs, nil, nil].%lazy_e`、xs は配列）は、ヒープの末尾に、その内部の配列の `%lazy_y` を覚えた Enumerator を作る。 -/
theorem arr_lazy_enumr {ms : Methods} {k a b : Nat} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Array#%lazy_e") (hb : arrGet st.heap b = some [.ref "Array" a, .nil, .nil]) :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) "%lazy_e" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧
      Env.lookup fs enumrRecv = .ref "Array" b ∧ Env.lookup fs enumrMeth = .sym "%lazy_y" := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  simp [dispatch, dispatchO]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_arrLazyE, invokeBuiltinO, invokeDefO,
    enumMethod]
  have hpr : (lazyEE).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hn : "NilClass" ∈ classAncestors Value.nil.className := by decide
  have he : "Enumerator" ∉ classAncestors (Value.ref "Array" a).className := by
    simp only [Value.className]; decide
  have ha : "Array" ∈ classAncestors (Value.ref "Array" a).className := by
    simp only [Value.className]; decide
  simp [lazyEE, denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons, denoteArgs_nil, dispatch, dispatchO, hb,
    cmpA, arraySendO, arrIndex, normIndex, Env.set, List.filter, enumS, caseO, caseSelect, lazyYName, lazyY2Name, lazyMkE, patsMatch, pickM, denoteList, CasePat.eval, caseEq, isAM, assign, var, symLit, evalBinOp, isAVH, reservedClassNames, isAV, hn, he, ha, newObj, ctorName, methodKey, bindO]
  simp only [table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
end SpinelSem
