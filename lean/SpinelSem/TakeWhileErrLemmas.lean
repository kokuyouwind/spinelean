import SpinelSem.ChunkErrMoreLemmas

/-!
# 段階78: `take_while` のブロックが、予約された Symbol のキーの例外より前に truthy でない値を返して止まる形

docs/decisions/2026-12-03-shift-uniq-block.md。

段階73・76 の `ChunkErrW` は、`%each_pack` が `n` 個の値を渡したあと例外で止まる形で、ブロックはどれも値を返す（`break` しない）
ことを前提にしていた。ブロックが途中で `break` で抜けてもよい形 `ChunkErrStopsW`（`YieldProtocol.lean`）を前提にすると、`take_while` の
ブロックが例外より前に truthy でない値を返したときは、例外にならずにそこまでの区切りの配列を返すことが言える。予約された Symbol の
キーで止まる `chunk` の Enumerator の `%each_pack` が `ChunkErrStopsW` を満たすこと（`enumr_chunk_pack_errStopsKF`）は
`ChunkEachLemmas.lean` にある。

- `enumr_take_while_errStopsW`: Enumerator の `take_while` の一般の仕様（例外で止まるか、truthy でない値で止まって配列を返すか）
- `enumr_chunk_take_while_errStopsK`: 予約された Symbol のキーで止まる `chunk` の Enumerator の `take_while`
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-! ## Enumerator の `take_while` -/

/-- **Enumerator の `take_while` の一般の仕様（例外で止まりうる形）**: `enumr_take_while_stopsW` と `enumr_take_while_errW` を合わせた形。
`%each_pack` が `n` 個の値を渡したあと例外で止まり、途中でブロックの `break` を素通りさせるなら（`ChunkErrStopsW`）、`take_while` は、
ブロックの値がどれも truthy なら `n` 個を集めたあと同じ例外で止まり（`J n vs`）、truthy でない値が来たらそこで止めて、それまでに
集めた値の配列を返す（`S vs`）。 -/
theorem enumr_take_while_errStopsW {ms : Methods} {k a n : Nat} {cl m : String} {rv : Value} {c : Ctx} {h : Heap}
    {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#take_while&")
    (hpack : ChunkErrStopsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (S : List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hSe : ∀ vs s (e : Env), S vs s → S vs { s with env := e })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        (if v'.truthy then J (i + 1) (vs ++ [v]) s' else S vs s')) :
    (∃ s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl m rv), s') ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (vs : List Value) (e : Env) (F : List Env), vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
        J n vs { s' with env := e, frames := F }) ∨
    (∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ arrGet s'.heap h.length = some vs ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ S vs s') := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrTakeWhileBody.hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_enumrTakeWhile]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod, hpr, withHomeO_false]
  simp [enumrTakeWhileBody, enumNeedBlockE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    enumPushE, Methods.find?, MethodDef.optOk, MethodDef.withDefaults, defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" q), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F vs, s.frames = E :: F ∧ F.length = st.frames.length ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    vs.length = i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := F }
  let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ ∃ E F vs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ arrGet s.heap q = some vs ∧
    HeapUpd (· = q) (st.heap ++ [HeapObj.arr []]) s.heap ∧ S vs { s with frames := F }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  obtain ⟨r, s', hrun, hcase⟩ := hpack YB
    (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) J' Q trivial (HeapUpd.refl _ _)
    (fun i s e ⟨E, F, vs, hF, h0, h1, h2, h3, h4, h5, h6, h7, hJ⟩ => ⟨E, F, vs, hF, h0, h1, h2, h3, h4, h5, h6, h7, hJe _ _ _ e hJ⟩)
    (fun i s t ⟨E, F, vs, hF, h0, h1, h2, h3, h4, h5, h6, h7, hJ⟩ =>
      ⟨E, F, vs, hF, h0, h1, h2, h3, h4, h5, h6, arrGet_append_list h7 t, hJh _ _ _ t hJ⟩)
    hJ'0 (by
      intro i hi s v ⟨E, F, vs, hF, hFl, hr, hm, hx, hy, hc, hvl, hva, hJs⟩ hus hR
      subst hYB
      have hus' : HeapUpd (fun j => st.heap.length ≤ j) st.heap s.heap :=
        HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hus)
      have hJ1 : J i vs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs
      obtain ⟨v', s2, hY2, he2, hf2, ⟨t, ht⟩, hJ2⟩ := hY i hi vs _ v hJ1 hus' (arrGet_lt hva) hR
      have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" q := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
      have hq2 : arrGet s2.heap q = some vs := by rw [ht]; exact arrGet_append_list hva _
      have hql : q < s2.heap.length := arrGet_lt hq2
      simp at he2 hf2
      by_cases hv' : v'.truthy = true
      · left
        have hpush : arraySendO c.mode q "<<" [v] s2 =
            (.ok (.ref "Array" q), { s2 with heap := s2.heap.set q (.arr (vs ++ [v])) }) := by
          simp [arraySendO, hq2, St.setHeap]
        refine ⟨.ref "Array" q, St.mk s.env s2.out (s2.heap.set q (.arr (vs ++ [v])))
          (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
        · rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
            yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self, dispatch_array, hpush]
        · rw [ht]
          exact (HeapUpd.append _ _ _).trans (HeapUpd.set (W := (· = st.heap.length)) rfl _)
        · simp only [hv', ite_true] at hJ2
          refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs ++ [v], rfl, by rw [hf2, hFl], ?_, ?_, ?_, ?_, ?_,
            by simp [hvl], arrGet_set_self hql _, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ _ s.env (hJq _ _ _ (.arr (vs ++ [v])) hJ2)
            simpa using this
      · right
        refine ⟨F.length, .nil, St.mk s.env s2.out s2.heap
          (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, by simp [hFl], by rw [hFl], ?_⟩
        · rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
            yieldM, yieldO, hm1, hY2, hv', he2, breakM, RubyM.throw]
        · simp only [hv'] at hJ2
          refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs, rfl, ?_, hq2, ?_, ?_⟩
          · simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
            simp [lookup_set_ne, hr]
          · rw [ht]; exact hus.trans (HeapUpd.append _ _ _)
          · have := hSe _ _ s.env hJ2
            simpa using this)
  rcases hcase with ⟨rfl, hu, e, F', E, F, vs, hF, -, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ | ⟨e, rfl, rfl, E, F, vs, hF, hr, hva, hu, hSn⟩
  · left
    have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [excFix_exc]
    refine ⟨_, rfl, heapUpd_alloc_mono hu, vs, hvl, by simpa [popFrameSt] using hva, e, F, by simpa [popFrameSt] using hJn⟩
  · right
    have hcb := callBlockO_brkOut (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [hr]
    refine ⟨vs, _, rfl, rfl, hva, ?_, by simpa using hSe _ _ st.env hSn⟩
    exact HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hu)

/-! ## 予約された Symbol のキーで止まる `chunk` の Enumerator の `take_while` -/

/-- **`chunk` の Enumerator の `take_while`（予約された Symbol のキーで止まりうる形）**: `xs` の先頭の `ks.length` 個のキーが
`ChunkKey` で次のキーが予約された Symbol のとき、それまでに閉じた区切りを `rs` とする。ブロックの値の真偽が区切りごとに `sel` で
決まるなら、`take_while` は、`rs` のどの区切りでも `sel` が真なら（`rs.all sel`）区切りを全部集めたあと RuntimeError
（`chunkReservedError`）で止まり、そうでなければ例外にならずに `rs.takeWhile sel` を表す新しい配列を返す。 -/
theorem enumr_chunk_take_while_errStopsK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {r : String} {sel : Value × List Value → Bool}
    (hms : NoDef ms "Enumerator#take_while&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (chunkAccK (ks.zip ys)).2.length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        I s' ∧ v'.truthy = sel (chunkAccK (ks.zip ys)).2[i]) :
    ((chunkAccK (ks.zip ys)).2.all sel = true ∧
      ∃ s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.error chunkReservedError, s') ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
        ∃ (vs : List Value) (e : Env) (F : List Env), arrGet s'.heap h.length = some vs ∧
          RunsAtF (h.length + 1) s'.heap vs (chunkAccK (ks.zip ys)).2 ∧ I { s' with env := e, frames := F }) ∨
    ((chunkAccK (ks.zip ys)).2.all sel = false ∧
      ∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok (.ref "Array" h.length), s') ∧
        s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
        RunsAtF (h.length + 1) s'.heap vs ((chunkAccK (ks.zip ys)).2.takeWhile sel) ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap) := by
  let rs := (chunkAccK (ks.zip ys)).2
  rcases enumr_take_while_errStopsW hms
    (enumr_chunk_pack_errStopsKF (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey hkeyr hck hr) Y st
    (fun i vs s => I s ∧ (rs.take i).all sel = true ∧ RunsAtF (h.length + 1) s.heap vs (rs.take i))
    (fun vs s => I s ∧ rs.all sel = false ∧ RunsAtF (h.length + 1) s.heap vs (rs.takeWhile sel)) hst
    (fun _ _ _ e ⟨hi, hd, hp⟩ => ⟨hIe _ e hi, hd, hp⟩)
    (fun _ _ _ t ⟨hi, hd, hp⟩ => ⟨hIh _ t hi, hd, hp.append t⟩)
    (fun _ _ _ o ⟨hi, hd, hp⟩ => ⟨hIq _ o hi, hd, hp.set_lt (by omega) o⟩)
    (fun _ _ e ⟨hi, hd, hp⟩ => ⟨hIe _ e hi, hd, hp⟩)
    ⟨hI0, by simp, by simp [RunsAtF]⟩
    (by
      intro i hi vs s v ⟨hIs, hall, hp⟩ hus hlt hv
      obtain ⟨v', s', hy, he, hf, ⟨t, ht⟩, hI', hg⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, he, hf, ⟨t, ht⟩, ?_⟩
      by_cases hvt : v'.truthy = true
      · simp only [hvt, ite_true]
        rw [hvt] at hg
        refine ⟨hI', take_all_succ hi hall hg.symm, ?_⟩
        rw [ht, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
        exact (hp.snoc hv).append t
      · simp only [hvt, Bool.false_eq_true, ite_false]
        have hsel : sel rs[i] = false := by rw [← hg]; simpa using hvt
        refine ⟨hI', ?_, ?_⟩
        · cases hA : rs.all sel
          · rfl
          · have := List.all_eq_true.1 hA rs[i] (List.getElem_mem hi)
            rw [hsel] at this; exact absurd this (by decide)
        · rw [takeWhile_eq_take_of (Nat.le_of_lt hi) hall (fun _ => hsel), ht]
          exact hp.append t)
    with ⟨s', hrun, hu, vs, e, F, -, hva, hI, hall, hR⟩ | ⟨vs, s', hrun, he, hva, hu, hI, hall, hR⟩
  · left
    rw [List.take_of_length_le (Nat.le_refl _)] at hall hR
    exact ⟨hall, s', hrun, hu, vs, e, F, hva, by simpa using hR, hI⟩
  · right
    exact ⟨hall, vs, s', hrun, he, hI, hva, hR, hu⟩

end SpinelSem
