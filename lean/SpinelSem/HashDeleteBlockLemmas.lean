import SpinelSem.PredIndexLemmas

/-!
# ブロックつきの Hash#delete の補題

docs/decisions/2026-12-24-eval-small-fixes.md。キーが Integer のとき。

- `hash_delete_blk_found`: キーがあれば、ブロックを呼ばずに組を消し、その値を返す
- `hash_delete_blk_missing`: キーがなければ、Hash を変えずにブロックにキーを渡し、ブロックの値を返す
-/

namespace SpinelSem

theorem builtinEnumTarget_hashDelete :
    builtinEnumTarget? "Hash#delete&" = some (hashDeleteBlkM, true) := by
  kernel_rfl

/-- キーがなければ、消しても組は変わらない。 -/
theorem hashErase_of_lookup_none {es : List (Value × Value)} {k : Value} (h : hashLookup es k = none) : hashErase es k = es := by
  simp only [hashLookup, List.lookup_eq_none_iff, List.mem_map, forall_exists_index, and_imp] at h
  refine List.filter_eq_self.2 fun p hp => ?_
  have := h _ p hp rfl
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq] at this ⊢
  exact fun he => this he.symm

theorem dispatch_hash_key_int (call : Callee) (c : Ctx) {s : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat}
    (hg : hashGet s.heap a = some (es, d, n)) (x : Int) :
    dispatch call (.ref "Hash" a) "key?" [.int x] c s = (.ok (.bool (hashLookup es (.int x)).isSome), s) := by
  rw [dispatch_hash]
  simp [hashSendO, hg, hashKeyIn, hashKeyLike, hashKeyOk, isNaNKey]

/-- **`h.delete(x) { … }` でキーがあるとき**: ブロックを呼ばずに、組を消してその値を返す（ブロックについての前提はない）。 -/
theorem hash_delete_blk_found {ms : Methods} {k a : Nat} {es : List (Value × Value)} {d v : Value} {n : Nat} {x : Int} {c : Ctx} {st : St}
    (hms : NoDef ms "Hash#delete&") (ha : hashGet st.heap a = some (es, d, n))
    (hv : hashLookup es (.int x) = some v) :
    table ms (k + 2) (blockName (methodKey "Hash" "delete")) [.ref "Hash" a, .int x] c st =
      (.ok v, st.setHeap a (.hash (hashErase es (.int x)) d n)) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_hashDelete, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [hashDeleteBlkM, enumMethod, withHomeO, catchRetO, Expr.hasProcRet, Expr.hasProcRetList]
  have hk : ∀ E, dispatch (table ms (k + 1)) (.ref "Hash" a) "key?" [.int x] c ⟨E, st.out, st.heap, st.frames⟩ =
      (.ok (.bool true), ⟨E, st.out, st.heap, st.frames⟩) := fun E => by
    rw [dispatch_hash_key_int (s := ⟨E, st.out, st.heap, st.frames⟩) _ _ ha, hv]; rfl
  have hd : ∀ E, dispatch (table ms (k + 1)) (.ref "Hash" a) "delete" [.int x] c ⟨E, st.out, st.heap, st.frames⟩ =
      (.ok v, ⟨E, st.out, st.heap.set a (.hash (hashErase es (.int x)) d n), st.frames⟩) := fun E => by
    rw [hash_delete_int (s := ⟨E, st.out, st.heap, st.frames⟩) _ _ ha, hv]; rfl
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, Env.lookup, selfKey, cmpA, blockMarker, denoteArgs_nil, denoteArgs_cons, hk, hd,
    St.setHeap]

/-- **`h.delete(x) { … }` でキーがないとき**: Hash は変わらず、ブロックに `x` を渡した値を返す。 -/
theorem hash_delete_blk_missing {ms : Methods} {k a : Nat} {es : List (Value × Value)} {d v : Value} {n : Nat} {x : Int} {c : Ctx}
    {st : St} {ub : Blk} (hms : NoDef ms "Hash#delete&") (hc : c.blk = some ub) (ha : hashGet st.heap a = some (es, d, n))
    (hv : hashLookup es (.int x) = none) (hub : ∀ E, ub [.int x] { st with env := E } = (.ok v, { st with env := E })) :
    table ms (k + 2) (blockName (methodKey "Hash" "delete")) [.ref "Hash" a, .int x] c st = (.ok v, st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_hashDelete, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [hashDeleteBlkM, enumMethod, withHomeO, catchRetO, Expr.hasProcRet, Expr.hasProcRetList]
  have he : st.heap.set a (.hash (hashErase es (.int x)) d n) = st.heap := by
    obtain ⟨hlt, h⟩ := List.getElem?_eq_some_iff.1 (heap_of_hashGet ha)
    rw [hashErase_of_lookup_none hv, ← h, List.set_getElem_self]
  have hk : ∀ E, dispatch (table ms (k + 1)) (.ref "Hash" a) "key?" [.int x] c ⟨E, st.out, st.heap, st.frames⟩ =
      (.ok (.bool false), ⟨E, st.out, st.heap, st.frames⟩) := fun E => by
    rw [dispatch_hash_key_int (s := ⟨E, st.out, st.heap, st.frames⟩) _ _ ha, hv]; rfl
  have hd : ∀ E, dispatch (table ms (k + 1)) (.ref "Hash" a) "delete" [.int x] c ⟨E, st.out, st.heap, st.frames⟩ =
      (.ok .nil, ⟨E, st.out, st.heap, st.frames⟩) := fun E => by
    rw [hash_delete_int (s := ⟨E, st.out, st.heap, st.frames⟩) _ _ ha, hv]; simp [St.setHeap, he]
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, Env.lookup, selfKey, cmpA, blockMarker, denoteArgs_nil, denoteArgs_cons, hk, hd,
    yieldM, yieldO, hc, hub]

end SpinelSem
