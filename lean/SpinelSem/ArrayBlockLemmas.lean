import SpinelSem.ReverseEachLemmas

/-!
# Array のブロックをとるメソッドの続き（`each_index`）

docs/decisions/2026-12-12-array-block-methods.md。

- `arr_each_index_stopsE`: **配列の `each_index`**（CRuby の `rb_ary_each_index` の写し `aryEachIndexE`）は、配列を書き換えない
  ブロックに添字 0, 1, …, 長さ - 1 を順に渡し、配列を返す。ブロックは `break` か例外で抜けてよい（`ChunkStopsE`）
-/

namespace SpinelSem

theorem builtinEnumTarget_aryEachIndex :
    builtinEnumTarget? "Array#each_index&" = some (enumMethod "Array" "each_index" [] [] aryEachIndexE, true) := by
  with_unfolding_all rfl

/-- **配列の `each_index`（途中で止まりうる形）**: 番地 `b` の配列 `xs` を書き換えないブロック（`¬ W b`）に、添字を 0 から順に
（`i` 番目に `i` を）渡し、どれも値を返せば配列を返す。ブロックは `break` か例外で抜けてよく、そのときは `each_index` も同じ
失敗で終わる。添字を 1 ずつ増やすので、Spinel のモードでは長さが Integer に収まることを前提にする。 -/
theorem arr_each_index_stopsE {W : Nat → Prop} {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Array#each_index&") (hbW : ¬ W b) (hb : arrGet h b = some xs)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807) (hfuel : xs.length < c.fuel) :
    ChunkStopsE W (fun y st => table ms (k + 3) (blockName (methodKey "Array" "each_index")) [.ref "Array" b]
      { c with blk := some y } st) (fun _ => True) h xs.length (fun i _ v => v = .int i) := by
  intro y st J Q _ hst hJ hJh h0 hy
  have hb' := hst.arrGet hbW hb
  obtain ⟨h1, h2, h3⟩ := hms
  dsimp only
  rw [table_succ]
  simp only [blockName, methodKey] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName]
  simp [builtinEnumTarget_aryEachIndex, invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  have hpr : (aryEachIndexE).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [aryEachIndexE, enumNeedBlockE, aryIncE, denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey,
    blockMarker, blockGivenM_run]
  let n := xs.length
  let E : Nat → Env := fun j => [(enumI, .int j), ("%block", Value.bool true), ("self", Value.ref "Array" b)]
  have hfits := fits_of_n hmode
  have hf0 : Fits c.mode 0 := fits_of_or (.inr ⟨by decide, by decide⟩)
  have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  simp only [whileM]
  generalize hW : whileLoop _ _ _ _ _ = Wr
  let P : Nat → St → Prop := fun i s => s.env = E i ∧ HeapUpd W h s.heap ∧ J i s
  let Q' : Error → St → Prop := fun e s => ((∃ d w, e = .brkOut d w) ∧ Q e s) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E })
  obtain ⟨r, s', hr, hcase⟩ : ∃ r s', Wr = (r, s') ∧ ((r = .ok .nil ∧ P n s') ∨ (∃ e, r = .error e ∧ Q' e s')) := by
    rw [← hW]
    refine whileLoop_count_err P (P n) Q' ?_ c.fuel 0 _ (Nat.zero_le _) (by omega) ⟨by simp [E, Env.set, enumI], hst, hJ _ _ _ h0⟩
    intro i s hi ⟨hes, hhs, hJs⟩
    have hb2 : arrGet s.heap b = some xs := hhs.arrGet hbW hb
    refine ⟨.bool (decide ((i : Int) < n)), s, ?_, ?_, ?_⟩
    · simp [rubym, var, hes, E, Env.lookup, List.lookup, enumI, binop, binopO, evalBinOp_lt, selfVal, evalSelf, liftE,
        selfKey, denoteArgs_nil, dispatch_array, arraySendO, hb2, n, show ("self" == "%i") = false by decide,
        show ("self" == "%block") = false by decide]
    · intro hin
      refine ⟨by simp; omega, ?_⟩
      have hi1 : Fits c.mode ((i : Int) + 1) := by
        have := hfits (i + 1) (by omega); simpa using this
      have hJ1 := hJ i s (E i) hJs
      rcases hy i hin { env := E i, out := s.out, heap := s.heap, frames := s.frames } (.int i) hJ1 hhs rfl with
        ⟨v', s2, hy1, he2, hh2, hJ2⟩ | ⟨d, w, s2, hy1, -, hQ⟩ | ⟨cl, m, rv, s2, hy1, hQ⟩
      · left
        refine ⟨.int (i + 1), { s2 with env := E (i + 1) }, ?_, ?_⟩
        · have hs : s = { env := E i, out := s.out, heap := s.heap, frames := s.frames } := by
            cases s; simp_all
          rw [hs]
          simp [rubym, var, E, Env.lookup, List.lookup, enumI, denote, denoteArgs_cons, denoteArgs_nil, yieldM, yieldO, blockMarker]
          dsimp only [E, enumI] at hy1 he2
          rw [hy1]
          simp [he2, strDeref, evalBinOp_add hi1, Env.set, liftE, bindO]
        · exact ⟨rfl, hhs.trans hh2, hJ _ _ (E (i + 1)) hJ2⟩
      all_goals
        right
        have hs : s = { env := E i, out := s.out, heap := s.heap, frames := s.frames } := by
          cases s; simp_all
      · refine ⟨.brkOut d w, s2, ?_, fun _ h => Error.noConfusion h, fun _ h => Error.noConfusion h,
          Or.inl ⟨⟨d, w, rfl⟩, by simpa using hQ s2.env⟩⟩
        rw [hs]
        simp [rubym, var, E, Env.lookup, List.lookup, enumI, denote, denoteArgs_cons, denoteArgs_nil, yieldM, yieldO, blockMarker]
        dsimp only [E, enumI] at hy1
        rw [hy1]
        rfl
      · refine ⟨.exc cl m rv, s2, ?_, fun _ h => Error.noConfusion h, fun _ h => Error.noConfusion h, Or.inr ⟨cl, m, rv, rfl, hQ⟩⟩
        rw [hs]
        simp [rubym, var, E, Env.lookup, List.lookup, enumI, denote, denoteArgs_cons, denoteArgs_nil, yieldM, yieldO, blockMarker]
        dsimp only [E, enumI] at hy1
        rw [hy1]
        rfl
    · intro hn
      subst hn
      exact ⟨by simp [n], hes, hhs, hJs⟩
  rw [hr]
  rcases hcase with ⟨rfl, hes', hhs', hJn⟩ | ⟨e, rfl, ⟨⟨d, w, rfl⟩, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩⟩
  · refine ⟨.ok (.ref "Array" b), { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hhs', hJ _ _ _ hJn⟩⟩
    simp [hes', E, List.lookup, enumI]
  · exact ⟨_, s', by simp [bindO], .inr ⟨_, rfl, hQ⟩⟩
  · refine ⟨.error (.exc cl m rv), s', by simp [bindO], .inr ⟨_, rfl, ?_⟩⟩
    simpa using hQ s'.env

end SpinelSem
