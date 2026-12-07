import SpinelSem.WiEachStopsLemmas

/-!
# `n.times` の Enumerator の例外で抜けてよい形と、ブロックつき `with_index(o)` の `break` だけの形

docs/decisions/2026-12-07-times-stops.md。

- `seq_enum_pack_E`・`times_chunkStopsE`（`EnumrSliceNextLemmas.lean` に置く）: 覚えたメソッドの呼び出しが値の列を順に渡す
  組み込みの繰り返し（`n.times` など）なら、`%each_pack` は `ChunkStopsE` の形（ブロックが成功して進むか、`break` か例外で
  抜けてよい）。`break` だけの形 `seq_enum_pack_W`・`times_packStopsW` はその系
- `enumr_with_index_stopsW`: ブロックつきの `with_index(o) { ... }` の `ChunkStopsW` 版（元の Enumerator が `break` だけで抜ける
  形のとき。`n.times` を `reverse_each` で包んだものなど）。`enumr_with_index_stopsE` と同じ組み立て
- `times_with_index_stopsE`・`times_wi_each_stopsE`: `n.times.with_index(o) { ... }` と `n.times.with_index(o).each { ... }` の、
  ブロックが例外で抜けてもよい形
-/

namespace SpinelSem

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
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E })) :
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
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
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
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v, .int (o + i)] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J (timesVals n).length s') ∨
        (∃ e, r = .error e ∧ Q e s')) :=
  enumr_wi_each_stopsE (Pb := fun _ => True) hms0 hms1 (times_chunkStopsE (k := k + 2) hms hbW hf hrecv hmeth hfuel)
    hfit Y st J Q hP trivial hst hJe hJh hJ0 hY

end SpinelSem
