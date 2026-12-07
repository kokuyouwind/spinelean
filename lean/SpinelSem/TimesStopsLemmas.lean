import SpinelSem.WiEachStopsLemmas

/-!
# `n.times` の Enumerator の例外で抜けてよい形と、ブロックつき `with_index(o)` の `break` だけの形

docs/decisions/2026-12-07-times-stops.md。

- `seq_enum_pack_E`: 覚えたメソッドの呼び出しが値の列を順に渡す組み込みの繰り返しなら、`%each_pack` は `ChunkStopsE` の形
  （ブロックが成功して進むか、`break` か例外で抜けてよい）。`seq_enum_pack_W` の例外の場合を足した形
- `times_chunkStopsE`: `n.times` の Enumerator の `%each_pack` は `ChunkStopsE` の形（`times_packStopsW` は `break` だけの形）
- `enumr_with_index_stopsW`: ブロックつきの `with_index(o) { ... }` の `ChunkStopsW` 版（元の Enumerator が `break` だけで抜ける
  形のとき。`n.times` を `reverse_each` で包んだものなど）。`enumr_with_index_stopsE` と同じ組み立て
- `times_with_index_stopsE`・`times_wi_each_stopsE`: `n.times.with_index(o) { ... }` と `n.times.with_index(o).each { ... }` の、
  ブロックが例外で抜けてもよい形
-/

namespace SpinelSem

/-- **`%each_pack` の一般の形（例外で抜けてよい形）**: 覚えたメソッド（`enumrKinds` の `j` 番目）の呼び出しが値の列 `ys` を順に渡す
組み込みの繰り返し（`blockLoop`）なら、`%each_pack` は `ys` を順にブロックに渡し、ブロックは成功して進むか、`break` か例外で
抜けてよい（`seq_enum_pack_W` の例外の場合を足した形）。 -/
theorem seq_enum_pack_E {W : Nat → Prop} {ms : Methods} {k a j : Nat} {f : String} {fs : List (String × Value)} {c : Ctx}
    {v : Value} {h : Heap} {nxt : Nat → St → Option Value} {ys : List Value}
    (hms : EnumrFree ms) (haW : ¬ W a) (hf : fieldsGet h a = some fs) (hmeth : Env.lookup fs enumrMeth = .sym f)
    (hj : j < (enumrKinds.map (enumrCallE true)).length)
    (hcs : caseSelect c.mode (Value.sym f) (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok j)
    (hrun : ∀ (y' : Blk) (s : St), fieldsGet s.heap a = some fs →
      denote (table ms (k + 1)) ((enumrKinds.map (enumrCallE true))[j]'hj) { mode := c.mode, fuel := c.fuel, blk := some y' }
        { env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)], out := s.out, heap := s.heap, frames := s.frames } =
      catchBrkO (blockLoop (packBlk ms k c y') nxt 0 c.fuel
        { env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)], out := s.out, heap := s.heap, frames := s.frames })
        (fun _ st' => (.ok v, st')))
    (hnx : ∀ i s, nxt i s = ys[i]?) (hfuel : ys.length < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun _ => True) h ys.length (seqR ys) := by
  intro y st J Q _ hst hJ hJh h0 hy
  have hf' : fieldsGet st.heap a = some fs := hst.fieldsGet haW hf
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%each_pack&" (by decide)
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName]
  rw [builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  simp only [hcs, caseO, pickM_denoteList_append _ _ _ j hj, hrun y st hf']
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let blk := packBlk ms k c y
  let I : Nat → St → Prop := fun i s => J i s ∧ HeapUpd W h s.heap ∧ s.env = P0
  let Q' : Error → St → Prop := fun e s => (∃ d w, e = .brkOut d w ∧ Q e s) ∨
    ∃ cl m rv, e = .exc cl m rv ∧ ∀ (E : Env), Q e { s with env := E }
  have hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', blk [ys[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [ys[i]] s = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨hJs, hhs, hes⟩
    have hJ1 := hJ i s (P0.set enumX ys[i]) hJs
    have hmk : List.lookup blockMarker (P0.set enumX ys[i]) = some (.bool true) := by
      simp [P0, Env.set, List.lookup, blockMarker, enumX]
    rcases hy i hi _ ys[i] hJ1 hhs ⟨hi, rfl⟩ with
      ⟨v, s', h1, he1, hh1, hJ2⟩ | ⟨d, w, s', h1, -, hQ⟩ | ⟨cl, m, rv, s', h1, hQ⟩
    · left
      refine ⟨v, { s' with env := P0 }, ?_, hJ _ _ _ hJ2, hhs.trans hh1, rfl⟩
      simp [blk, packBlk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, h1, Env.lookup_set_self]
      rw [he1]; simp [P0, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      refine ⟨_, _, ?_, .inl ⟨d, w, rfl, hQ⟩⟩
      simp [blk, packBlk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, h1, Env.lookup_set_self]
    · right
      refine ⟨.exc cl m rv, { s' with env := restoreVars P0 [enumX, enumY] s'.env }, ?_,
        .inr ⟨cl, m, rv, rfl, fun E => by simpa using hQ E⟩⟩
      simp [blk, packBlk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, h1, Env.lookup_set_self]
  rcases blockLoop_seq_stops hnx I Q' hstep c.fuel 0 { env := P0, out := st.out, heap := st.heap, frames := st.frames }
      (by omega) (by omega) (show I 0 _ from ⟨hJ 0 st P0 h0, hst, rfl⟩) with
    ⟨ws, s', hb, hJ', hh', -⟩ | ⟨e, s', hb, hk⟩
  · refine ⟨.ok v, { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hh', ?_⟩⟩
    · simp only [blk, P0] at hb; simp only [hb, catchBrkO]; rfl
    · simpa using hJ _ _ st.env hJ'
  · rcases hk with ⟨d, w, rfl, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
    · refine ⟨_, _, ?_, .inr ⟨_, rfl, hQ⟩⟩
      simp only [blk, P0] at hb; simp only [hb]; rfl
    · refine ⟨_, _, ?_, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩
      simp only [blk, P0] at hb; simp only [hb]; rfl

/-- **`n.times` の Enumerator の `%each_pack`（例外で抜けてよい形）**: `0, 1, …, n - 1` を順にブロックに渡し、ブロックは成功して
進むか、`break` か例外で抜けてよい（`times_packStopsW` の例外の場合を足した形）。 -/
theorem times_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a : Nat} {n : Int} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} (hms : EnumrFree ms) (haW : ¬ W a) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .int n)
    (hmeth : Env.lookup fs enumrMeth = .sym "times") (hfuel : (timesVals n).length < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun _ => True) h (timesVals n).length (seqR (timesVals n)) := by
  refine seq_enum_pack_E (j := 13) (nxt := timesNext n) (v := .int n) hms haW hf hmeth (by decide)
    (by cases c.mode <;> rfl) ?_ (timesNext_eq n) hfuel
  intro y' s hfs
  simp [enumrKinds, enumrCallE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hfs, hrecv, denoteArgs_nil, List.lookup]
  rfl

/-- **ブロックつきの `with_index(o) { ... }` の一般の仕様（`ChunkStopsW` の形）**: `enumr_with_index_stopsE` の、元の Enumerator の
`%each_pack` が `ChunkStopsW` の形（`n.times` を `reverse_each` で包んだものなど）で、ブロックが例外で抜けない場合。 -/
theorem enumr_with_index_stopsW {W : Nat → Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {Pa : Heap → Prop}
    {R0 : Nat → Heap → Value → Prop} {o : Int}
    (hms : NoDef ms "Enumerator#with_index&")
    (hb : ChunkStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => Pa s.heap) h n R0)
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hPa : Pa st.heap) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R0 i s.heap v →
      (∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ Q (.brkOut d w) s')) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" a, .int o] { c with blk := some Y } st =
        (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
  obtain ⟨r, s', hrun, hcase⟩ := wi_core_stopsW hb hfit Y st
    [("%i", Value.int o), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a), ("%a", Value.int o)]
    (by simp [WiFrame, List.lookup, blockMarker]) J Q hPa hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : (enumrWithIndexE ((Expr.var enumU).ite (Expr.int 0) (Expr.var cmpA))).hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_withIndex]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  simp only [hpr, withHomeO_false]
  simp [enumrWithIndexE, denote, rubym, selfKey, cmpA, enumU, blockGivenM, blockMarker, isAM]
  simp [enumI, Env.set, Env.lookup, List.lookup, List.filter, selfVal, evalSelf, liftE, denoteArgs_nil]
  simp [selfKey]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  have hYB' : yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 4)) wiBodyE { c with blk := some Y }) = YB := by
    rw [← hYB]; congr 1; simp [wiBodyE, denote, rubym, enumI]
  subst hYB'
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  rcases hcase with ⟨v', rfl, hu, hJn⟩ | ⟨d, w, rfl, hd, hQ⟩
  · erw [hrun]
    exact ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, hu, by simpa using hJe _ _ st.env hJn⟩⟩
  · erw [hrun]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩

/-- **`n.times.with_index(o) { |x, i| ... }`（例外で抜けてよい形）**: 番地 `a` の Enumerator が `n.times` を覚えていれば、
`x = i`（`timesVals n` の `i` 番目）と添字 `o + i` をブロックに渡す。ブロックは成功して進むか、`break` か例外で抜けてよい
（`enumr_with_index_stopsE` に `times_chunkStopsE` を重ねる）。ブロックは `a` を書き換えない。 -/
theorem times_with_index_stopsE {W : Nat → Prop} {ms : Methods} {k a : Nat} {o n : Int} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#with_index&")
    (haW : ¬ W a) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .int n)
    (hmeth : Env.lookup fs enumrMeth = .sym "times") (hfuel : (timesVals n).length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ (timesVals n).length → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < (timesVals n).length) s v, J i s → HeapUpd W h s.heap → seqR (timesVals n) i s.heap v →
      (∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ Q (.brkOut d w) s') ∨
      (∃ cl m rv s', Y [v, .int (o + i)] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" a, .int o] { c with blk := some Y } st =
        (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J (timesVals n).length s') ∨
        (∃ e, r = .error e ∧ Q e s')) :=
  enumr_with_index_stopsE (Pa := fun _ => True) hms1 (times_chunkStopsE (k := k + 2) hms haW hf hrecv hmeth hfuel)
    hfit Y st J Q trivial hst hJe hJh hJ0 hY

/-- **`n.times.with_index(o).each { |x, i| ... }`（例外で抜けてよい形）**: `times_wi_each_stopsW` の、ブロックが例外で抜けてもよい
形（`enumr_wi_each_stopsE` に `times_chunkStopsE` を重ねる）。 -/
theorem times_wi_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b : Nat} {o n : Int} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} (hms : EnumrFree ms) (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Enumerator#%with_index_each&")
    (hbW : ¬ W b) (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .int n)
    (hmeth : Env.lookup fs enumrMeth = .sym "times") (hfuel : (timesVals n).length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ (timesVals n).length → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hP : WiRecv st.heap a b o) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < (timesVals n).length) s v, J i s → HeapUpd W h s.heap → seqR (timesVals n) i s.heap v →
      (∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ Q (.brkOut d w) s') ∨
      (∃ cl m rv s', Y [v, .int (o + i)] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J (timesVals n).length s') ∨
        (∃ e, r = .error e ∧ Q e s')) :=
  enumr_wi_each_stopsE (Pb := fun _ => True) hms0 hms1 (times_chunkStopsE (k := k + 2) hms hbW hf hrecv hmeth hfuel)
    hfit Y st J Q hP trivial hst hJe hJh hJ0 hY

end SpinelSem
