import SpinelSem.ChunkKeyIndexLemmas
import SpinelSem.DropWhileLemmas
import SpinelSem.SliceMapLemmas

/-!
# 予約された Symbol のキーの例外を `reject`・`each_with_index`・`take_while`・`drop_while` へ、`chunk_while`・`slice_when` の `each_with_index`

docs/decisions/2026-12-03-chunk-err-more.md。

- `enumr_reject_errW`・`enumr_each_with_index_errW`・`enumr_take_while_errW`・`enumr_drop_while_errW`: 
  `enumr_map_errW`・`enumr_select_errW` と同じ形の、`%each_pack` が途中で例外で止まるとき（`ChunkErrW`）の一般の仕様。
  `take_while` は、止まるまでに渡された値でブロックの値がどれも truthy のとき（途中で `break` しないとき）だけを言う
- `enumr_chunk_reject_errK`・`enumr_chunk_each_with_index_errK`・`enumr_chunk_take_while_errK`・`enumr_chunk_drop_while_errK`:
  予約された Symbol のキーで止まる `chunk` の Enumerator の場合
- `enumr_slice_each_with_index_v`・`enumr_slice_each_with_index`: `chunk_while`・`slice_when` の Enumerator の `each_with_index`
-/

namespace SpinelSem


/-! ## 一般の仕様: `%each_pack` が途中で例外で止まるとき -/

/-- **Enumerator の `reject` が止まる形**（`enumr_reject_yieldsW` の失敗版）。 -/
theorem enumr_reject_errW {ms : Methods} {k a n : Nat} {cl m : String} {rv : Value} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#reject&")
    (hpack : ChunkErrW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs else vs ++ [v]) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl m rv), s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ ∃ (vs : List Value) (e : Env) (F : List Env), J n vs { s' with env := e, frames := F } :=
  (enumr_reject_endW hms rfl Y st J hst hJe hJh hJq hJ0 hY).2 cl m rv hpack

/-- **Enumerator の `each_with_index` が止まる形**（`enumr_each_with_index_yields` の失敗版）: `%each_pack` が `n` 個を渡したあと
例外で止まれば、`each_with_index` も同じ例外で止まる。ブロックは `i` 番目の値と添字 `.int i` を受ける。 -/
theorem enumr_each_with_index_errW {ms : Methods} {k a n : Nat} {cl m : String} {rv : Value}
    {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#each_with_index&")
    (hmode : c.mode = .cruby ∨ n < 9223372036854775807)
    (hpack : ChunkErrW (fun _ => False) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) h n R (.exc cl m rv))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → (∃ t, s.heap = h ++ t) → R i s.heap v →
      ∃ v' s', Y [v, .int i] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl m rv), s') ∧ (∃ t, s'.heap = h ++ t) ∧ ∃ (e : Env) (F : List Env), J n { s' with env := e, frames := F } :=
  (enumr_each_with_index_endW hms hmode rfl Y st J hst hJe hJh hJ0 hY).2 cl m rv hpack

/-- **Enumerator の `take_while` が止まる形**（`enumr_take_while_stopsW` の失敗版）: `%each_pack` が `n` 個を渡したあと例外で
止まり、渡された値でブロックの値がどれも truthy なら（途中で `break` しないなら）、`take_while` も同じ例外で止まる。 -/
theorem enumr_take_while_errW {ms : Methods} {k a n : Nat} {cl m : String} {rv : Value} {c : Ctx} {h : Heap}
    {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#take_while&") (hvo : ValsOther h a)
    (hpack : ChunkErrW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ v'.truthy = true ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (vs ++ [v]) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl m rv), s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (vs : List Value) (e : Env) (F : List Env), vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
        J n vs { s' with env := e, frames := F } := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrTakeWhileBody.hasProcRet = false := by decide
  have hv := hvo.denote_eq
  rw [← hst] at hv
  have hv' : ∀ call body c' fr out, denote call (enumrValsE body) c'
      ⟨[("%block", .bool true), ("self", .ref "Enumerator" a)], out, st.heap, fr⟩ =
      denote call body c' ⟨[("%block", .bool true), ("self", .ref "Enumerator" a)], out, st.heap, fr⟩ :=
    fun call body c' fr out => hv _ _ _ _ (by simp [curRef, ctorKey, selfKey, List.lookup]) rfl
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrTakeWhile]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [hpr, Methods.find?, withHomeO, enumrTakeWhileBody, hv', enumrTakeWhileBodyP, enumNeedBlockE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    enumPushE, Methods.find?, Expr.hasProcRet, Expr.hasProcRetList,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" q), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F vs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    vs.length = i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := F }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  obtain ⟨s', hrun, hu, e, F', E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ := hpack YB
    (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) J' trivial (HeapUpd.refl _ _)
    (fun i s e ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ => ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJe _ _ _ e hJ⟩)
    (fun i s t ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ =>
      ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, arrGet_append_list h7 t, hJh _ _ _ t hJ⟩)
    hJ'0 (by
      intro i hi s v ⟨E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJs⟩ hus hR
      subst hYB
      have hus' : HeapUpd (fun j => st.heap.length ≤ j) st.heap s.heap :=
        HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hus)
      have hJ1 : J i vs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs
      obtain ⟨v', s2, hY2, hv', he2, ⟨t, ht⟩, hJ2⟩ := hY i hi vs _ v hJ1 hus' (arrGet_lt hva) hR
      have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" q := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
      have hq2 : arrGet s2.heap q = some vs := by rw [ht]; exact arrGet_append_list hva _
      have hql : q < s2.heap.length := arrGet_lt hq2
      simp at he2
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
      · refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs ++ [v], rfl, ?_, ?_, ?_, ?_, ?_,
          by simp [hvl], arrGet_set_self hql _, ?_⟩
        all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
        · simp [lookup_set_ne, hr]
        · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
        · simp
        · simp
        · simp
        · have := hJe _ _ _ s.env (hJq _ _ _ (.arr (vs ++ [v])) hJ2)
          simpa using this)
  have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hcb]
  simp only [excFix_exc]
  refine ⟨_, rfl, heapUpd_alloc_mono hu, vs, hvl, by simpa [popFrameSt] using hva, e, F, by simpa [popFrameSt] using hJn⟩

/-- **Enumerator の `drop_while` が止まる形**（`enumr_drop_while_yieldsW` の失敗版）: `%each_pack` が `n` 個を渡したあと例外で
止まれば、`drop_while` も同じ例外で止まる。不変条件の進め方は `enumr_drop_while_yieldsW` と同じ。 -/
theorem enumr_drop_while_errW {ms : Methods} {k a n : Nat} {cl m : String} {rv : Value} {c : Ctx} {h : Heap}
    {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#drop_while&")
    (hpack : ChunkErrW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv))
    (Y : Blk) (st : St) (J : Nat → Bool → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i d vs s (e : Env), J i d vs s → J i d vs { s with env := e })
    (hJh : ∀ i d vs s (t : Heap), J i d vs s → J i d vs { s with heap := s.heap ++ t })
    (hJq : ∀ i d vs s (o : HeapObj), J i d vs s → J i d vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 false [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i false vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (!v'.truthy) (if v'.truthy then vs else vs ++ [v]) s')
    (hD : ∀ i (_ : i < n) vs s v, J i true vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v → J (i + 1) true (vs ++ [v]) s) :
    ∃ s', table ms (k + 5) (blockName "Enumerator#drop_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl m rv), s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (d : Bool) (vs : List Value) (e : Env) (F : List Env), arrGet s'.heap h.length = some vs ∧
        J n d vs { s' with env := e, frames := F } :=
  (enumr_drop_while_endW hms rfl Y st J hst hJe hJh hJq hJ0 hY hD).2 cl m rv hpack

/-! ## 途中の要素で止まる（予約された Symbol のキーかブロックの例外。`ChunkStop`）`chunk` の Enumerator -/

/-- **`chunk` の Enumerator の `reject` が途中の要素で止まる**:
`xs` の先頭の `ks.length` 個のキーが `ChunkKey` で、次の要素で止まる（`ChunkStop`: キーが予約された Symbol か、ブロック（Proc）
が例外 `.exc cl msg rv` を起こす）なら、それまでに閉じた区切りを順にブロックに渡したあと、同じ例外で止まる。 -/
theorem enumr_chunk_reject_errG {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {cl msg : String} {rv : Value}
    (hms : NoDef ms "Enumerator#reject&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hstop : ChunkStop (fun j => h.length ≤ j) ms c.mode h p ys[ks.length] (.exc cl msg rv)) (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (chunkAccK (ks.zip ys)).2.length) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs else vs ++ [v]) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl msg rv), s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (vs : List Value) (e : Env) (F : List Env), J (chunkAccK (ks.zip ys)).2.length vs { s' with env := e, frames := F } :=
  enumr_reject_errW hms (enumr_chunk_pack_errGF (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey hstop hck)
    Y st J hst hJe hJh hJq hJ0 hY

/-- `enumr_chunk_reject_errG` の、キーが予約された Symbol の場合（RuntimeError の `chunkReservedError` で止まる）。 -/
theorem enumr_chunk_reject_errK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {r : String}
    (hms : NoDef ms "Enumerator#reject&")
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
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (chunkAccK (ks.zip ys)).2.length) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs else vs ++ [v]) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error chunkReservedError, s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (vs : List Value) (e : Env) (F : List Env), J (chunkAccK (ks.zip ys)).2.length vs { s' with env := e, frames := F } :=
  enumr_chunk_reject_errG hms hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey (.reserved hkeyr hr) hck Y st J hst hJe hJh hJq
    hJ0 hY

/-- **`chunk` の Enumerator の `each_with_index` が途中の要素で止まる**:
`xs` の先頭の `ks.length` 個のキーが `ChunkKey` で、次の要素で止まる（`ChunkStop`: キーが予約された Symbol か、ブロック（Proc）
が例外 `.exc cl msg rv` を起こす）なら、それまでに閉じた区切り `[キー, 要素の配列]` を、0 から数えた添字と一緒に順にブロックに渡したあと、同じ例外で止まる。
Spinel のモードでは要素の数が `2^63 - 1` より小さいことを前提にする。 -/
theorem enumr_chunk_each_with_index_errG {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {cl msg : String} {rv : Value}
    (hms : NoDef ms "Enumerator#each_with_index&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hstop : ChunkStop (fun _ => False) ms c.mode h p ys[ks.length] (.exc cl msg rv)) (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < (chunkAccK (ks.zip ys)).2.length) s v, J i s → (∃ t, s.heap = h ++ t) →
      runRF h.length (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v, .int i] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl msg rv), s') ∧ (∃ t, s'.heap = h ++ t) ∧
      ∃ (e : Env) (F : List Env), J (chunkAccK (ks.zip ys)).2.length { s' with env := e, frames := F } := by
  have hpack := enumr_chunk_pack_errG (W := fun _ => False) (k := k) (c := c) hms0 hms1 hms2
    (by simp) (by simp) (by simp) hf hrecv hmeth hw ha hj hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (heapUpd_false_iff.1 hu))
    hstop hck
  have hn : (chunkAccK (ks.zip ys)).2.length ≤ ys.length := by
    have := chunkAccK_length_le (ks.zip ys); simp [List.length_zip] at this; omega
  exact enumr_each_with_index_errW hms
    (by rcases hmode with hm | hm; exact .inl hm; exact .inr (by omega)) hpack Y st J hst hJe hJh hJ0 hY

/-- `enumr_chunk_each_with_index_errG` の、
キーが予約された Symbol の場合（RuntimeError の `chunkReservedError` で止まる）。 -/
theorem enumr_chunk_each_with_index_errK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {r : String}
    (hms : NoDef ms "Enumerator#each_with_index&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < (chunkAccK (ks.zip ys)).2.length) s v, J i s → (∃ t, s.heap = h ++ t) →
      runRF h.length (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v, .int i] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error chunkReservedError, s') ∧ (∃ t, s'.heap = h ++ t) ∧
      ∃ (e : Env) (F : List Env), J (chunkAccK (ks.zip ys)).2.length { s' with env := e, frames := F } :=
  enumr_chunk_each_with_index_errG hms hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hmode hkey (.reserved
    (fun k' c' s hm hu => hkeyr k' c' s hm (heapUpd_false_iff.1 hu)) hr) hck Y st J hst hJe hJh hJ0 hY

/-- **`chunk` の Enumerator の `take_while` が途中の要素で止まる**:
`xs` の先頭の `ks.length` 個のキーが `ChunkKey` で、次の要素で止まる（`ChunkStop`: キーが予約された Symbol か、ブロック（Proc）
が例外 `.exc cl msg rv` を起こす）なら、それまでに閉じた区切りでブロックの値がどれも truthy なら、区切りを順に集めたあと同じ例外で止まる。
止まるまでに結果の配列（番地 `h.length`）に集めたのは閉じた区切りすべて。 -/
theorem enumr_chunk_take_while_errG {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {cl msg : String} {rv : Value}
    (hms : NoDef ms "Enumerator#take_while&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hstop : ChunkStop (fun j => h.length ≤ j) ms c.mode h p ys[ks.length] (.exc cl msg rv)) (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (_ : i < (chunkAccK (ks.zip ys)).2.length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ v'.truthy = true ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl msg rv), s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (vs : List Value) (e : Env) (F : List Env), arrGet s'.heap h.length = some vs ∧
        RunsAtF (h.length + 1) s'.heap vs (chunkAccK (ks.zip ys)).2 ∧ I { s' with env := e, frames := F } := by
  obtain ⟨s', hrun, hu, vs, e, F, hvl, hva, hI, hR⟩ := enumr_take_while_errW hms (ValsOther.of_meth hf hmeth)
    (enumr_chunk_pack_errGF (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey hstop hck) Y st
    (fun i vs s => I s ∧ RunsAtF (h.length + 1) s.heap vs ((chunkAccK (ks.zip ys)).2.take i)) hst
    (fun _ _ _ e ⟨hi, hr⟩ => ⟨hIe _ e hi, hr⟩) (fun _ _ _ t ⟨hi, hr⟩ => ⟨hIh _ t hi, hr.append t⟩)
    (fun _ _ _ o ⟨hi, hr⟩ => ⟨hIq _ o hi, hr.set_lt (by omega) o⟩)
    ⟨hI0, by simp [RunsAtF]⟩ (by
      intro i hi vs s v ⟨hIs, hr⟩ hus hlt hv
      obtain ⟨v', s', hy, ht, he, ⟨t, ht'⟩, hI'⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, ht, he, ⟨t, ht'⟩, hI', ?_⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
      rw [ht']; exact (hr.snoc hv).append t)
  refine ⟨s', hrun, hu, vs, e, F, hva, ?_, hI⟩
  rw [List.take_of_length_le (Nat.le_refl _)] at hR
  simpa using hR

/-- `enumr_chunk_take_while_errG` の、キーが予約された Symbol の場合（RuntimeError の `chunkReservedError` で止ま
る）。 -/
theorem enumr_chunk_take_while_errK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {r : String}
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
    (hY : ∀ i (_ : i < (chunkAccK (ks.zip ys)).2.length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ v'.truthy = true ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error chunkReservedError, s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (vs : List Value) (e : Env) (F : List Env), arrGet s'.heap h.length = some vs ∧
        RunsAtF (h.length + 1) s'.heap vs (chunkAccK (ks.zip ys)).2 ∧ I { s' with env := e, frames := F } :=
  enumr_chunk_take_while_errG hms hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey (.reserved hkeyr hr) hck Y st I hst hIe hIh
    hIq hI0 hY

/-- **`chunk` の Enumerator の `drop_while` が途中の要素で止まる**:
`xs` の先頭の `ks.length` 個のキーが `ChunkKey` で、次の要素で止まる（`ChunkStop`: キーが予約された Symbol か、ブロック（Proc）
が例外 `.exc cl msg rv` を起こす）なら、それまでに閉じた区切りを順にブロックに渡したあと（捨てるのをやめたあとはブロックを呼ばない）、同じ例外で止まる。 -/
theorem enumr_chunk_drop_while_errG {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {cl msg : String} {rv : Value}
    (hms : NoDef ms "Enumerator#drop_while&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hstop : ChunkStop (fun j => h.length ≤ j) ms c.mode h p ys[ks.length] (.exc cl msg rv)) (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (J : Nat → Bool → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i d vs s (e : Env), J i d vs s → J i d vs { s with env := e })
    (hJh : ∀ i d vs s (t : Heap), J i d vs s → J i d vs { s with heap := s.heap ++ t })
    (hJq : ∀ i d vs s (o : HeapObj), J i d vs s → J i d vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 false [] st)
    (hY : ∀ i (_ : i < (chunkAccK (ks.zip ys)).2.length) vs s v, J i false vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (!v'.truthy) (if v'.truthy then vs else vs ++ [v]) s')
    (hD : ∀ i (_ : i < (chunkAccK (ks.zip ys)).2.length) vs s v, J i true vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkAccK (ks.zip ys)).2 i s.heap v → J (i + 1) true (vs ++ [v]) s) :
    ∃ s', table ms (k + 5) (blockName "Enumerator#drop_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl msg rv), s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (d : Bool) (vs : List Value) (e : Env) (F : List Env), arrGet s'.heap h.length = some vs ∧
        J (chunkAccK (ks.zip ys)).2.length d vs { s' with env := e, frames := F } :=
  enumr_drop_while_errW hms (enumr_chunk_pack_errGF (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey hstop hck)
    Y st J hst hJe hJh hJq hJ0 hY hD

/-- `enumr_chunk_drop_while_errG` の、キーが予約された Symbol の場合（RuntimeError の `chunkReservedError` で止ま
る）。 -/
theorem enumr_chunk_drop_while_errK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {r : String}
    (hms : NoDef ms "Enumerator#drop_while&")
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
    (Y : Blk) (st : St) (J : Nat → Bool → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i d vs s (e : Env), J i d vs s → J i d vs { s with env := e })
    (hJh : ∀ i d vs s (t : Heap), J i d vs s → J i d vs { s with heap := s.heap ++ t })
    (hJq : ∀ i d vs s (o : HeapObj), J i d vs s → J i d vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 false [] st)
    (hY : ∀ i (_ : i < (chunkAccK (ks.zip ys)).2.length) vs s v, J i false vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (!v'.truthy) (if v'.truthy then vs else vs ++ [v]) s')
    (hD : ∀ i (_ : i < (chunkAccK (ks.zip ys)).2.length) vs s v, J i true vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkAccK (ks.zip ys)).2 i s.heap v → J (i + 1) true (vs ++ [v]) s) :
    ∃ s', table ms (k + 5) (blockName "Enumerator#drop_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error chunkReservedError, s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (d : Bool) (vs : List Value) (e : Env) (F : List Env), arrGet s'.heap h.length = some vs ∧
        J (chunkAccK (ks.zip ys)).2.length d vs { s' with env := e, frames := F } :=
  enumr_chunk_drop_while_errG hms hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey (.reserved hkeyr hr) hck Y st J hst hJe hJh
    hJq hJ0 hY hD

/-! ## `chunk_while`・`slice_when` の Enumerator の `each_with_index` -/

/-- **`chunk_while`・`slice_when` の Enumerator の `each_with_index`**（Proc の値は真偽だけを使う形）:
`xs.chunk_while { ... }.each_with_index { |r, i| ... }`・`xs.slice_when { ... }.each_with_index { |r, i| ... }` は、
区切りの配列（`sliceRuns`）を、0 から数えた添字と一緒に順にブロックに渡す。Spinel のモードでは要素の数が `2^63 - 1` より
小さいことを前提にする（添字を1ずつ足すため）。 -/
theorem enumr_slice_each_with_index_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool}
    (hms : NoDef ms "Enumerator#each_with_index&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < (sliceRuns (sliceCut inv g) ys).length) s v, J i s → (∃ t, s.heap = h ++ t) →
      sliceR (sliceRuns (sliceCut inv g) ys) i s.heap v →
      ∃ v' s', Y [v, .int i] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok r, s') ∧ s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J (sliceRuns (sliceCut inv g) ys).length s' := by
  have hpackW := enumr_slice_pack_yieldsF_v inv (W := fun _ => False) (k := k) (c := c) hms0 hms1 hms2
    (by simp) (by simp) (by simp) hf hrecv hmeth hw ha hfuel
    (fun a ha x hx k' c' s hm hu => hcall a ha x hx k' c' s hm (heapUpd_false_iff.1 hu))
  have hpack := chunkYields_of_W (ChunkYieldsW.mono_R (fun _ _ _ h => sliceRF_sliceR h) hpackW)
  have hn : (sliceRuns (sliceCut inv g) ys).length ≤ ys.length := sliceRuns_length_le _ _
  exact enumr_each_with_index_yields hms
    (by rcases hmode with hm | hm; exact .inl hm; exact .inr (by omega)) hpack Y st J hst hJe hJh hJ0 hY

/-- `enumr_slice_each_with_index_v` の、Proc が真偽値を返す形。 -/
theorem enumr_slice_each_with_index (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool}
    (hms : NoDef ms "Enumerator#each_with_index&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < (sliceRuns (sliceCut inv g) ys).length) s v, J i s → (∃ t, s.heap = h ++ t) →
      sliceR (sliceRuns (sliceCut inv g) ys) i s.heap v →
      ∃ v' s', Y [v, .int i] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok r, s') ∧ s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J (sliceRuns (sliceCut inv g) ys).length s' :=
  enumr_slice_each_with_index_v inv hms hms0 hms1 hms2 hf hrecv hmeth hw ha hfuel hmode
    (fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩) Y st J hst hJe hJh hJ0 hY

end SpinelSem
