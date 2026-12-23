import SpinelSem.SliceMapLemmas
import SpinelSem.TmpWriteProtocol

/-!
# ブロックが例外で抜ける Enumerator の `select`・`reject`・`filter_map`

docs/decisions/2026-12-06-select-exc.md。`enumr_map_stopsE`（`MapExcLemmas.lean`）と同じ形で、`%each_pack` が
ブロックの `break` か例外で抜けてよい形（`ChunkStopsE`）で値を渡すときの `select`・`filter`・`find_all`・`reject`・`filter_map` の
一般の仕様を示す。ブロックがどれも値を返せば集めた新しい配列を返し、どこかで例外で抜ければメソッドも同じ例外で止まる。

- `enumr_select_stopsET`: `select`・`filter`・`find_all`（ブロックの値が truthy の要素を集める）。`%each_pack` は回しているあいだだけ
  番地 `T` を書き換えてよい（`ChunkStopsET`。docs/decisions/2026-12-09-hash-ewo-two.md）
- `enumr_select_stopsETB`: 利用者のブロックが `break` で抜けてもよく、`%each_pack` が `ChunkStopsETB` の形
  （docs/decisions/2026-12-09-map-select-break.md）。`enumr_select_stopsET` はその系
- `enumr_select_stopsE`: その `T` が空の形（`ChunkStopsE`）
- `enumr_reject_stopsE`: `reject`（ブロックの値が truthy でない要素を集める）
- `enumr_filter_map_stopsE`: `filter_map`（truthy なブロックの値を集める）

`%each_pack` の約束ごとは、配列・Range の `each` の Enumerator なら `arr_enum_stopsE`・`range_enum_stopsE`、ArithmeticSequence なら
`aseq_enum_chunkStopsE` が出す。
-/

namespace SpinelSem

/-- **ブロックが例外で抜けてよい Enumerator の `select`・`filter`・`find_all` の一般の仕様**: `enumr_map_stopsE` と同じ前提で、
`i` 回目のブロックは、値 `v'` を返して不変条件を `J (i + 1) (if v'.truthy then vs ++ [v] else vs)` に進めるか、例外で抜けて `Q` を
満たすとする。このとき、ブロックがどれも値を返せばブロックの値が truthy の要素を集めた新しい配列（番地 `h.length`）を返し、
例外で抜ければ同じ例外で止まって `Q` を満たす。`enumr_select_endWM` の正常に終わる形の、例外を許した形。`%each_pack` は回している
あいだだけ `h` の中の番地 `T` を書き換えてよく（`ChunkStopsET`）、`J` は `T` の書き換えで、`Q` は長さを変えない `T` の書き換えで
崩れないこと。ブロックは `break` で抜けてもよく（`d` は呼び出し元より外の深さ）、そのときメソッドも同じ `break` で止まって `Q` を
満たす。`%each_pack` が `break` で抜けたあとも `T` を戻すなら（`ChunkStopsETB` の `B`）、止まったときのヒープは `h` から `W0` と
結果の配列だけを書き換えたもの（docs/decisions/2026-12-09-map-select-break.md）。
例外についても同じ（`ChunkStopsETX` の `X`。docs/decisions/2026-12-09-tmp-write-exc-restore.md）。 -/
theorem enumr_select_stopsETX {B X : Prop} {ms : Methods} {k a n : Nat} {f : String} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
    {W0 T : Nat → Prop} {P : St → Prop}
    (hW0 : ∀ j, W0 j → j < h.length) (hT : ∀ j, T j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (hpack : ChunkStopsETX B X (fun j => W0 j ∨ j = h.length) T
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.arr []]) n R)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJT : ∀ i vs s (H : Heap), J i vs s → HeapUpd T s.heap H → J i vs { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => W0 j ∨ T j ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (if v'.truthy then vs ++ [v] else vs) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ vs, r = .ok (.ref "Array" h.length) ∧ s'.env = st.env ∧ vs.length ≤ n ∧ arrGet s'.heap h.length = some vs ∧
          HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∨
        (∃ cl m rv, r = .error (.exc cl m rv) ∧ Q (.exc cl m rv) s' ∧
          (X → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap)) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧
          (B → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap))) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t } :=
    fun i vs s t hJ => hJT i vs s _ hJ (HeapUpd.append _ _ _)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, hpc, htgt]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [enumrSelBody, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO, enumPushE,
    Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, withHomeO,
    selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" q), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F vs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    vs.length ≤ i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := F }
  let Q' : Error → St → Prop := fun e s => (∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∧
    ((∃ cl m rv, e = .exc cl m rv) ∨ ∃ d w, e = .brkOut d w ∧ d < st.frames.length)
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  let S0 : St := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)
  have hJ'e : ∀ i s (e : Env), J' i s → J' i { s with env := e } :=
    fun i s e ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ => ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJe _ _ _ e hJ⟩
  have hJ'T : ∀ i s (H : Heap), J' i s → HeapUpd T s.heap H → J' i { s with heap := H } :=
    fun i s H ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ hu =>
      ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, hu.arrGet (fun h => Nat.lt_irrefl _ (hT _ h)) h7, hJT _ _ _ H hJ hu⟩
  have hQ'T : ∀ e s (H : Heap), Q' e s → HeapUpd T s.heap H → H.length = s.heap.length → Q' e { s with heap := H } :=
    fun e s H ⟨hQ, he⟩ hu hl => ⟨fun E => hQT _ _ H (hQ E) hu hl, he⟩
  let WQ : Nat → Prop := fun j => W0 j ∨ j = st.heap.length
  have hq0 : ¬ W0 q := fun h => Nat.lt_irrefl _ (hW0 _ h)
  let YB : Blk := yieldBlkO [enumX] [enumX, enumY, cmpVar] ((denoteArgs (table ms (k + 4)) [Expr.var enumX] >>= fun x => do
      let __do_lift ← yieldM x
      if __do_lift.truthy = true then do
          let __do_lift ← var "%r"
          let __do_lift_1 ← denoteArgs (table ms (k + 4)) [Expr.var enumX]
          dispatch (table ms (k + 4)) __do_lift "<<" __do_lift_1
        else pure Value.nil : RubyM Value) { c with blk := some Y })
  have hstep : ∀ i (_ : i < n) s v, J' i s → HeapUpd (fun j => WQ j ∨ T j) (st.heap ++ [HeapObj.arr []]) s.heap →
      R i s.heap v →
      (∃ v' s', YB [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd WQ s.heap s'.heap ∧ J' (i + 1) s') ∨
      (∃ d w s', YB [v] s = (.error (.brkOut d w), s') ∧ d < S0.frames.length ∧ (B → HeapUpd WQ s.heap s'.heap) ∧
        ∀ E : Env, Q' (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', YB [v] s = (.error (.exc cl m rv), s') ∧ (X → HeapUpd WQ s.heap s'.heap) ∧
        ∀ E : Env, Q' (.exc cl m rv) { s' with env := E }) := by
    intro i hi s v ⟨E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJs⟩ hus hR
    have hus' : HeapUpd (fun j => W0 j ∨ T j ∨ st.heap.length ≤ j) st.heap s.heap :=
      HeapUpd.mono (fun j (hj : WQ j ∨ T j) => hj.elim (fun hj => hj.elim .inl (fun hj => .inr (.inr (Nat.le_of_eq hj.symm))))
        (fun hj => .inr (.inl hj))) ((HeapUpd.append _ _ _).trans hus)
    have hJ1 : J i vs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs
    have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
      rw [lookup_set_ne _ _ (by decide)]; exact hm
    rcases hY i hi vs _ v hJ1 hus' (arrGet_lt hva) hR with ⟨v', s2, hY2, he2, hu2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hB2, hQ⟩ |
      ⟨cl, m, rv, s2, hY2, hX2, hQ⟩
    · left
      have hq2 : arrGet s2.heap q = some vs := hu2.arrGet hq0 hva
      have hql : q < s2.heap.length := arrGet_lt hq2
      simp at he2
      have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" q := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
      by_cases hv' : v'.truthy = true
      · have hpush : arraySendO c.mode q "<<" [v] s2 =
            (.ok (.ref "Array" q), { s2 with heap := s2.heap.set q (.arr (vs ++ [v])) }) := by
          simp [arraySendO, hq2, St.setHeap]
        refine ⟨.ref "Array" q, St.mk s.env s2.out (s2.heap.set q (.arr (vs ++ [v])))
          (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
        · dsimp only [YB]
          rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
            yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self, dispatch_array, hpush, hr1]
        · exact (hu2.mono (fun j hj => .inl hj)).trans (HeapUpd.set (W := WQ) (.inr rfl) _)
        · simp only [hv', ite_true] at hJ2
          refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs ++ [v], rfl, ?_, ?_, ?_, ?_, ?_,
            by simp; omega, arrGet_set_self hql _, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ _ s.env (hJq _ _ _ (.arr (vs ++ [v])) hJ2)
            simpa using this
      · refine ⟨.nil, St.mk s.env s2.out s2.heap
          (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
        · dsimp only [YB]
          rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
            yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self]
        · exact hu2.mono (fun j hj => .inl hj)
        · simp only [hv', ite_false, Bool.false_eq_true] at hJ2
          refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs, rfl, ?_, ?_, ?_, ?_, ?_,
            by omega, hq2, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ _ s.env hJ2
            simpa using this
    · right; left
      refine ⟨d, w, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
        by simp [S0]; omega, fun hb => (hB2 hb).mono fun _ h => .inl h,
        fun E' => ⟨fun E'' => by simpa using hQ E'', .inr ⟨d, w, rfl, hd⟩⟩⟩
      dsimp only [YB]
      rw [yieldBlkO_cons hF]
      simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
        yieldM, yieldO, hm1, hY2]
    · right; right
      refine ⟨cl, m, rv, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
        fun hx => (hX2 hx).mono fun _ h => .inl h, fun E' => ⟨fun E'' => by simpa using hQ E'', .inl ⟨cl, m, rv, rfl⟩⟩⟩
      dsimp only [YB]
      rw [yieldBlkO_cons hF]
      simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
        yieldM, yieldO, hm1, hY2]
  obtain ⟨r, s', hrun, hcase⟩ := hpack YB S0 J' Q' (hP _ rfl) (HeapUpd.refl _ _) hJ'e hJ'T hQ'T hJ'0 hstep
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  rcases hcase with ⟨v', rfl, he', hu, E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ | ⟨e, rfl, ⟨hQ, he⟩, hB, hX⟩
  · have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
    erw [hcb]
    simp only [hr]
    refine ⟨_, _, rfl, .inl ⟨rfl, rfl, vs, hvl, hva, ?_, ?_⟩⟩
    · exact HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hu)
    · have := hJe _ _ _ st.env hJn
      simpa using this
  · rcases he with ⟨cl, m, rv, rfl⟩ | ⟨d, w, rfl, hd⟩
    · have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
      erw [hcb]
      simp only [excFix_exc]
      refine ⟨_, _, rfl, .inr (.inl ⟨cl, m, rv, rfl, ?_, fun hx => ?_⟩)⟩
      · simpa [popFrameSt] using hQ (s'.frames.headD E1)
      · exact HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm))
          ((HeapUpd.append _ _ _).trans (hX hx cl m rv rfl))
    · have hcb := callBlockO_brkOut_ne (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun (Nat.ne_of_lt hd)
      erw [hcb]
      refine ⟨_, _, rfl, .inr (.inr ⟨d, w, rfl, hd, ?_, fun hb => ?_⟩)⟩
      · simpa [popFrameSt] using hQ (s'.frames.headD E1)
      · exact HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm))
          ((HeapUpd.append _ _ _).trans (hB hb d w rfl))


/-- **`enumr_select_stopsETX` の `X` が偽の場合**（`break` のあとだけ `T` が戻る形。`chunkStopsETX_of_B`）。 -/
theorem enumr_select_stopsETB {B : Prop} {ms : Methods} {k a n : Nat} {f : String} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
    {W0 T : Nat → Prop} {P : St → Prop}
    (hW0 : ∀ j, W0 j → j < h.length) (hT : ∀ j, T j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (hpack : ChunkStopsETB B (fun j => W0 j ∨ j = h.length) T
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.arr []]) n R)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJT : ∀ i vs s (H : Heap), J i vs s → HeapUpd T s.heap H → J i vs { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => W0 j ∨ T j ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (if v'.truthy then vs ++ [v] else vs) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ vs, r = .ok (.ref "Array" h.length) ∧ s'.env = st.env ∧ vs.length ≤ n ∧ arrGet s'.heap h.length = some vs ∧
          HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∨
        (∃ cl m rv, r = .error (.exc cl m rv) ∧ Q (.exc cl m rv) s') ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧
          (B → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap))) := by
  obtain ⟨r, s', hrun, hc⟩ := enumr_select_stopsETX (X := False) htgt hms hpc hW0 hT hP (chunkStopsETX_of_B hpack) Y st J Q hst hJe hJT hQT hJq hJ0
    (fun i hi vs s v hJ hu hl hR => (hY i hi vs s v hJ hu hl hR).imp id (Or.imp id
      (fun ⟨cl, m, rv, s', h1, hQ⟩ => ⟨cl, m, rv, s', h1, False.elim, hQ⟩)))
  exact ⟨r, s', hrun, hc.imp id (Or.imp (fun ⟨cl, m, rv, h1, hQ, _⟩ => ⟨cl, m, rv, h1, hQ⟩) id)⟩

/-- **ブロックが例外で抜けてよい Enumerator の `select`・`filter`・`find_all` の一般の仕様**: `enumr_select_stopsETB` の `B` が偽で、
ブロックが `break` で抜けない形。`%each_pack` は回しているあいだだけ `h` の中の番地 `T` を書き換えてよい（`ChunkStopsET`）。 -/
theorem enumr_select_stopsET {ms : Methods} {k a n : Nat} {f : String} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
    {W0 T : Nat → Prop} {P : St → Prop}
    (hW0 : ∀ j, W0 j → j < h.length) (hT : ∀ j, T j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (hpack : ChunkStopsET (fun j => W0 j ∨ j = h.length) T
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.arr []]) n R)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJT : ∀ i vs s (H : Heap), J i vs s → HeapUpd T s.heap H → J i vs { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => W0 j ∨ T j ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (if v'.truthy then vs ++ [v] else vs) s') ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ vs, r = .ok (.ref "Array" h.length) ∧ s'.env = st.env ∧ vs.length ≤ n ∧ arrGet s'.heap h.length = some vs ∧
          HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∨
        (∃ cl m rv, r = .error (.exc cl m rv) ∧ Q (.exc cl m rv) s')) := by
  obtain ⟨r, s', hrun, hc⟩ := enumr_select_stopsETB (B := False)
    (Q := fun e s => (∃ cl m rv, e = .exc cl m rv) ∧ Q e s) htgt hms hpc hW0 hT hP (chunkStopsETB_of_ET hpack) Y st J
    hst hJe hJT (fun e s H hQ hu hl => ⟨hQ.1, hQT e s H hQ.2 hu hl⟩) hJq hJ0
    (fun i hi vs s v hJ hu hl hR => (hY i hi vs s v hJ hu hl hR).imp id
      (fun ⟨cl, m, rv, s', h1, hQ⟩ => .inr ⟨cl, m, rv, s', h1, fun E => ⟨⟨cl, m, rv, rfl⟩, hQ E⟩⟩))
  refine ⟨r, s', hrun, ?_⟩
  rcases hc with hc | ⟨cl, m, rv, h1, _, hQ⟩ | ⟨d, w, _, _, ⟨⟨_, _, _, he⟩, _⟩, _⟩
  · exact .inl hc
  · exact .inr ⟨cl, m, rv, h1, hQ⟩
  · cases he

/-- **ブロックが例外で抜けてよい Enumerator の `select`・`filter`・`find_all` の一般の仕様（回しているあいだに書き換える番地が
ない形）**: `enumr_select_stopsET` の `T` が空の場合（`chunkStopsET_of_E`）。 -/
theorem enumr_select_stopsE {ms : Methods} {k a n : Nat} {f : String} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
    {W0 : Nat → Prop} {P : St → Prop}
    (hW0 : ∀ j, W0 j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (hpack : ChunkStopsE (fun j => W0 j ∨ j = h.length)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.arr []]) n R)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (if v'.truthy then vs ++ [v] else vs) s') ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ vs, r = .ok (.ref "Array" h.length) ∧ s'.env = st.env ∧ vs.length ≤ n ∧ arrGet s'.heap h.length = some vs ∧
          HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∨
        (∃ cl m rv, r = .error (.exc cl m rv) ∧ Q (.exc cl m rv) s')) :=
  enumr_select_stopsET (T := fun _ => False) htgt hms hpc hW0 (fun _ h => h.elim) hP (chunkStopsET_of_E hpack) Y st J Q hst hJe
    (fun i vs s H hJ hu => by obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu; exact hJh i vs s t hJ)
    (fun e s H hQ hu hl => by
      obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu
      obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      simpa using hQ) hJq hJ0
    (fun i hi vs s v hJ hu => hY i hi vs s v hJ (hu.mono fun _ h => h.elim .inl fun h => h.elim False.elim .inr))

/-- **ブロックが例外で抜けてよい Enumerator の `reject` の一般の仕様**: `enumr_select_stopsE` の、ブロックの値が truthy で
ない要素を集める形。`enumr_reject_endWM` の正常に終わる形の、例外を許した形。 -/
theorem enumr_reject_stopsE {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#reject&")
    {W0 : Nat → Prop} {P : St → Prop}
    (hW0 : ∀ j, W0 j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (hpack : ChunkStopsE (fun j => W0 j ∨ j = h.length)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.arr []]) n R)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (if v'.truthy then vs else vs ++ [v]) s') ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ vs, r = .ok (.ref "Array" h.length) ∧ s'.env = st.env ∧ vs.length ≤ n ∧ arrGet s'.heap h.length = some vs ∧
          HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∨
        (∃ cl m rv, r = .error (.exc cl m rv) ∧ Q (.exc cl m rv) s')) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrReject]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [enumrRejBody, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO, enumPushE,
    Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, withHomeO,
    selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" q), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F vs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    vs.length ≤ i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := F }
  let Q' : Error → St → Prop := fun e s => ∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  let S0 : St := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)
  have hJ'e : ∀ i s (e : Env), J' i s → J' i { s with env := e } :=
    fun i s e ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ => ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJe _ _ _ e hJ⟩
  have hJ'h : ∀ i s (t : Heap), J' i s → J' i { s with heap := s.heap ++ t } :=
    fun i s t ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ =>
      ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, arrGet_append_list h7 t, hJh _ _ _ t hJ⟩
  let WQ : Nat → Prop := fun j => W0 j ∨ j = st.heap.length
  have hq0 : ¬ W0 q := fun h => Nat.lt_irrefl _ (hW0 _ h)
  let YB : Blk := yieldBlkO [enumX] [enumX, enumY, cmpVar] ((denoteArgs (table ms (k + 4)) [Expr.var enumX] >>= fun x => do
      let __do_lift ← yieldM x
      if __do_lift.truthy = true then pure Value.nil else do
          let __do_lift ← var "%r"
          let __do_lift_1 ← denoteArgs (table ms (k + 4)) [Expr.var enumX]
          dispatch (table ms (k + 4)) __do_lift "<<" __do_lift_1 : RubyM Value) { c with blk := some Y })
  have hstep : ∀ i (_ : i < n) s v, J' i s → HeapUpd WQ (st.heap ++ [HeapObj.arr []]) s.heap → R i s.heap v →
      (∃ v' s', YB [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd WQ s.heap s'.heap ∧ J' (i + 1) s') ∨
      (∃ d w s', YB [v] s = (.error (.brkOut d w), s') ∧ d < S0.frames.length ∧ ∀ E : Env, Q' (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', YB [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q' (.exc cl m rv) { s' with env := E }) := by
    intro i hi s v ⟨E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJs⟩ hus hR
    have hus' : HeapUpd (fun j => W0 j ∨ st.heap.length ≤ j) st.heap s.heap :=
      HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hus)
    have hJ1 : J i vs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs
    have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
      rw [lookup_set_ne _ _ (by decide)]; exact hm
    rcases hY i hi vs _ v hJ1 hus' (arrGet_lt hva) hR with ⟨v', s2, hY2, he2, hu2, hJ2⟩ | ⟨cl, m, rv, s2, hY2, hQ⟩
    · left
      have hq2 : arrGet s2.heap q = some vs := hu2.arrGet hq0 hva
      have hql : q < s2.heap.length := arrGet_lt hq2
      simp at he2
      have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" q := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
      by_cases hv' : v'.truthy = false
      · have hpush : arraySendO c.mode q "<<" [v] s2 =
            (.ok (.ref "Array" q), { s2 with heap := s2.heap.set q (.arr (vs ++ [v])) }) := by
          simp [arraySendO, hq2, St.setHeap]
        refine ⟨.ref "Array" q, St.mk s.env s2.out (s2.heap.set q (.arr (vs ++ [v])))
          (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
        · dsimp only [YB]
          rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
            yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self, dispatch_array, hpush, hr1]
        · exact (hu2.mono (fun j hj => .inl hj)).trans (HeapUpd.set (W := WQ) (.inr rfl) _)
        · simp only [hv', ite_false, Bool.false_eq_true] at hJ2
          refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs ++ [v], rfl, ?_, ?_, ?_, ?_, ?_,
            by simp; omega, arrGet_set_self hql _, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ _ s.env (hJq _ _ _ (.arr (vs ++ [v])) hJ2)
            simpa using this
      · refine ⟨.nil, St.mk s.env s2.out s2.heap
          (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
        · dsimp only [YB]
          rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
            yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self]
        · exact hu2.mono (fun j hj => .inl hj)
        · simp only [hv', ite_true] at hJ2
          refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs, rfl, ?_, ?_, ?_, ?_, ?_,
            by omega, hq2, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ _ s.env hJ2
            simpa using this
    · right; right
      refine ⟨cl, m, rv, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
        fun E' => ⟨cl, m, rv, rfl, fun E'' => by simpa using hQ E''⟩⟩
      dsimp only [YB]
      rw [yieldBlkO_cons hF]
      simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
        yieldM, yieldO, hm1, hY2]
  obtain ⟨r, s', hrun, hcase⟩ := hpack YB S0 J' Q' (hP _ rfl) (HeapUpd.refl _ _) hJ'e hJ'h hJ'0 hstep
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  rcases hcase with ⟨v', rfl, he', hu, E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ | ⟨e, rfl, cl, m, rv, rfl, hQ⟩
  · have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
    erw [hcb]
    simp only [hr]
    refine ⟨_, _, rfl, .inl ⟨rfl, rfl, vs, hvl, hva, ?_, ?_⟩⟩
    · exact HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hu)
    · have := hJe _ _ _ st.env hJn
      simpa using this
  · have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
    erw [hcb]
    simp only [excFix_exc]
    refine ⟨_, _, rfl, .inr ⟨cl, m, rv, rfl, ?_⟩⟩
    simpa [popFrameSt] using hQ (s'.frames.headD E1)

/-- **ブロックが例外で抜けてよい Enumerator の `filter_map` の一般の仕様**: `enumr_select_stopsE` の、truthy なブロックの値
そのものを集める形。`enumr_filter_map_endWM` の正常に終わる形の、例外を許した形。 -/
theorem enumr_filter_map_stopsE {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#filter_map&") (hvo : ValsOther h a)
    {W0 : Nat → Prop} {P : St → Prop}
    (hW0 : ∀ j, W0 j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (hpack : ChunkStopsE (fun j => W0 j ∨ j = h.length)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.arr []]) n R)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (if v'.truthy then vs ++ [v'] else vs) s') ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#filter_map") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ vs, r = .ok (.ref "Array" h.length) ∧ s'.env = st.env ∧ vs.length ≤ n ∧ arrGet s'.heap h.length = some vs ∧
          HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∨
        (∃ cl m rv, r = .error (.exc cl m rv) ∧ Q (.exc cl m rv) s')) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrFilterMapBody.hasProcRet = false := by decide
  have hv := hvo.denote_eq
  rw [← hst] at hv
  have hv' : ∀ call body c' fr out, denote call (enumrValsE body) c'
      ⟨[("%block", .bool true), ("self", .ref "Enumerator" a)], out, st.heap, fr⟩ =
      denote call body c' ⟨[("%block", .bool true), ("self", .ref "Enumerator" a)], out, st.heap, fr⟩ :=
    fun call body c' fr out => hv _ _ _ _ (by simp [curRef, ctorKey, selfKey, List.lookup]) rfl
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrFilterMap]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [hpr, Methods.find?, withHomeO, enumrFilterMapBody, hv', enumrFilterMapBodyP, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO, enumPushE,
    Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, withHomeO,
    selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" q), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F vs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    vs.length ≤ i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := F }
  let Q' : Error → St → Prop := fun e s => ∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  let S0 : St := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)
  have hJ'e : ∀ i s (e : Env), J' i s → J' i { s with env := e } :=
    fun i s e ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ => ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJe _ _ _ e hJ⟩
  have hJ'h : ∀ i s (t : Heap), J' i s → J' i { s with heap := s.heap ++ t } :=
    fun i s t ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ =>
      ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, arrGet_append_list h7 t, hJh _ _ _ t hJ⟩
  let WQ : Nat → Prop := fun j => W0 j ∨ j = st.heap.length
  have hq0 : ¬ W0 q := fun h => Nat.lt_irrefl _ (hW0 _ h)
  let YB : Blk := yieldBlkO [enumX] [enumX, enumY, cmpVar] ((do
      let __do_lift ← denoteArgs (table ms (k + 4)) [Expr.var enumX] >>= yieldM
      let __do_lift ← assign "%y" __do_lift
      let __do_lift ← var "%y"
      if __do_lift.truthy = true then do
          let __do_lift ← var "%r"
          let __do_lift_1 ← denoteArgs (table ms (k + 4)) [Expr.var enumY]
          dispatch (table ms (k + 4)) __do_lift "<<" __do_lift_1
        else pure Value.nil : RubyM Value) { c with blk := some Y })
  have hstep : ∀ i (_ : i < n) s v, J' i s → HeapUpd WQ (st.heap ++ [HeapObj.arr []]) s.heap → R i s.heap v →
      (∃ v' s', YB [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd WQ s.heap s'.heap ∧ J' (i + 1) s') ∨
      (∃ d w s', YB [v] s = (.error (.brkOut d w), s') ∧ d < S0.frames.length ∧ ∀ E : Env, Q' (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', YB [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q' (.exc cl m rv) { s' with env := E }) := by
    intro i hi s v ⟨E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJs⟩ hus hR
    have hus' : HeapUpd (fun j => W0 j ∨ st.heap.length ≤ j) st.heap s.heap :=
      HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hus)
    have hJ1 : J i vs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs
    have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
      rw [lookup_set_ne _ _ (by decide)]; exact hm
    rcases hY i hi vs _ v hJ1 hus' (arrGet_lt hva) hR with ⟨v', s2, hY2, he2, hu2, hJ2⟩ | ⟨cl, m, rv, s2, hY2, hQ⟩
    · left
      have hq2 : arrGet s2.heap q = some vs := hu2.arrGet hq0 hva
      have hql : q < s2.heap.length := arrGet_lt hq2
      simp at he2
      have hr1 : ((E.set "%x" v).set "%y" v').lookup "%r" = .ref "Array" q := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr)]
      have hr0 : E.lookup "%r" = .ref "Array" q := Env.lookup_of_lookup hr
      by_cases hv' : v'.truthy = true
      · have hpush : arraySendO c.mode q "<<" [v'] { s2 with env := (E.set "%x" v).set "%y" v' } =
            (.ok (.ref "Array" q), { s2 with env := (E.set "%x" v).set "%y" v', heap := s2.heap.set q (.arr (vs ++ [v'])) }) := by
          simp [arraySendO, hq2, St.setHeap]
        refine ⟨.ref "Array" q, St.mk s.env s2.out (s2.heap.set q (.arr (vs ++ [v'])))
          (restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" v).set "%y" v') :: s2.frames), ?_, rfl, ?_, ?_⟩
        · dsimp only [YB]
          rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
            yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self, dispatch_array, hpush, hr0, assign_run]
        · exact (hu2.mono (fun j hj => .inl hj)).trans (HeapUpd.set (W := WQ) (.inr rfl) _)
        · simp only [hv', ite_true] at hJ2
          refine ⟨restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" v).set "%y" v'), s2.frames, vs ++ [v'], rfl, ?_, ?_, ?_, ?_, ?_,
            by simp; omega, arrGet_set_self hql _, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ _ s.env (hJq _ _ _ (.arr (vs ++ [v'])) hJ2)
            simpa using this
      · refine ⟨.nil, St.mk s.env s2.out s2.heap
          (restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" v).set "%y" v') :: s2.frames), ?_, rfl, ?_, ?_⟩
        · dsimp only [YB]
          rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
            yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self, assign_run]
        · exact hu2.mono (fun j hj => .inl hj)
        · simp only [hv', ite_false, Bool.false_eq_true] at hJ2
          refine ⟨restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" v).set "%y" v'), s2.frames, vs, rfl, ?_, ?_, ?_, ?_, ?_,
            by omega, hq2, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ _ s.env hJ2
            simpa using this
    · right; right
      refine ⟨cl, m, rv, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
        fun E' => ⟨cl, m, rv, rfl, fun E'' => by simpa using hQ E''⟩⟩
      dsimp only [YB]
      rw [yieldBlkO_cons hF]
      simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
        yieldM, yieldO, hm1, hY2, assign_run]
  obtain ⟨r, s', hrun, hcase⟩ := hpack YB S0 J' Q' (hP _ rfl) (HeapUpd.refl _ _) hJ'e hJ'h hJ'0 hstep
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  rcases hcase with ⟨v', rfl, he', hu, E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ | ⟨e, rfl, cl, m, rv, rfl, hQ⟩
  · have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
    erw [hcb]
    simp only [hr]
    refine ⟨_, _, rfl, .inl ⟨rfl, rfl, vs, hvl, hva, ?_, ?_⟩⟩
    · exact HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hu)
    · have := hJe _ _ _ st.env hJn
      simpa using this
  · have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
    erw [hcb]
    simp only [excFix_exc]
    refine ⟨_, _, rfl, .inr ⟨cl, m, rv, rfl, ?_⟩⟩
    simpa [popFrameSt] using hQ (s'.frames.headD E1)

/-- **`enumr_filter_map_stopsE` の、値を2つ渡す Enumerator の形**: `enumr_map_stopsE_two` と同じく、`ValsTwo` の Enumerator の
`filter_map` は `%each_pack` がまとめた2要素の配列を分けてブロックに渡す（前提 `hR2`・`hsplit` の意味は `enumr_map_stopsE_two`）。 -/
theorem enumr_filter_map_stopsE_two {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#filter_map&") (hvt : ValsTwo h a)
    {W0 : Nat → Prop} {P : St → Prop}
    (hW0 : ∀ j, W0 j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (hpack : ChunkStopsE (fun j => W0 j ∨ j = h.length)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.arr []]) n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (Y : Blk) (hsplit : ∀ s p x0 x1, arrGet s.heap p = some [x0, x1] → Y [x0, x1] s = Y [.ref "Array" p] s)
    (st : St) (J : Nat → List Value → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (if v'.truthy then vs ++ [v'] else vs) s') ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#filter_map") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ vs, r = .ok (.ref "Array" h.length) ∧ s'.env = st.env ∧ vs.length ≤ n ∧ arrGet s'.heap h.length = some vs ∧
          HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∨
        (∃ cl m rv, r = .error (.exc cl m rv) ∧ Q (.exc cl m rv) s')) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrFilterMapBody.hasProcRet = false := by decide
  have hv := hvt.denote_eq
  rw [← hst] at hv
  have hv' : ∀ call body c' fr out, denote call (enumrValsE body) c'
      ⟨[("%block", .bool true), ("self", .ref "Enumerator" a)], out, st.heap, fr⟩ =
      denote call body.splitYield c' ⟨[("%block", .bool true), ("self", .ref "Enumerator" a)], out, st.heap, fr⟩ :=
    fun call body c' fr out => hv _ _ _ _ (by simp [curRef, ctorKey, selfKey, List.lookup]) rfl
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrFilterMap]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [hpr, Methods.find?, withHomeO, enumrFilterMapBody, hv', enumrFilterMapBodyP, Expr.splitYield, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO, enumPushE,
    Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, withHomeO,
    selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, bindO]
  erw [show (enumrValsE enumrFilterMapBodyP).hasProcRet = false from hpr]
  simp only []
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" q), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F vs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    vs.length ≤ i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := F }
  let Q' : Error → St → Prop := fun e s => ∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  let S0 : St := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)
  have hJ'e : ∀ i s (e : Env), J' i s → J' i { s with env := e } :=
    fun i s e ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ => ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJe _ _ _ e hJ⟩
  have hJ'h : ∀ i s (t : Heap), J' i s → J' i { s with heap := s.heap ++ t } :=
    fun i s t ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ =>
      ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, arrGet_append_list h7 t, hJh _ _ _ t hJ⟩
  let WQ : Nat → Prop := fun j => W0 j ∨ j = st.heap.length
  have hq0 : ¬ W0 q := fun h => Nat.lt_irrefl _ (hW0 _ h)
  let YB : Blk := yieldBlkO [enumX] [enumX, enumY, cmpVar] ((denoteArgs (table ms (k + 4))
      [Expr.send (Expr.var enumX) "[]" [Expr.int 0], Expr.send (Expr.var enumX) "[]" [Expr.int 1]] >>= fun x => do
      let x ← yieldM x
      let _ ← assign enumY x
      let __do_lift ← var enumY
      if __do_lift.truthy = true then do
          let __do_lift ← var "%r"
          let __do_lift_1 ← denoteArgs (table ms (k + 4)) [Expr.var enumY]
          dispatch (table ms (k + 4)) __do_lift "<<" __do_lift_1
        else pure Value.nil : RubyM Value) { c with blk := some Y })
  have hstep : ∀ i (_ : i < n) s v, J' i s → HeapUpd WQ (st.heap ++ [HeapObj.arr []]) s.heap → R i s.heap v →
      (∃ v' s', YB [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd WQ s.heap s'.heap ∧ J' (i + 1) s') ∨
      (∃ d w s', YB [v] s = (.error (.brkOut d w), s') ∧ d < S0.frames.length ∧ ∀ E : Env, Q' (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', YB [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q' (.exc cl m rv) { s' with env := E }) := by
    intro i hi s v ⟨E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJs⟩ hus hR
    obtain ⟨p, x0, x1, hvp, hp⟩ := hR2 _ _ _ hR
    subst hvp
    have hus' : HeapUpd (fun j => W0 j ∨ st.heap.length ≤ j) st.heap s.heap :=
      HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hus)
    have hJ1 : J i vs { env := E.set "%x" (.ref "Array" p), out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs
    have hm1 : List.lookup blockMarker (E.set "%x" (.ref "Array" p)) = some (.bool true) := by
      rw [lookup_set_ne _ _ (by decide)]; exact hm
    rcases hY i hi vs _ (.ref "Array" p) hJ1 hus' (arrGet_lt hva) hR with ⟨v', s2, hY2, he2, hu2, hJ2⟩ | ⟨cl, m, rv, s2, hY2, hQ⟩
    · left
      have hq2 : arrGet s2.heap q = some vs := hu2.arrGet hq0 hva
      have hql : q < s2.heap.length := arrGet_lt hq2
      simp at he2
      have hr1 : ((E.set "%x" (.ref "Array" p)).set "%y" v').lookup "%r" = .ref "Array" q := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr)]
      have hr0 : E.lookup "%r" = .ref "Array" q := Env.lookup_of_lookup hr
      by_cases hv' : v'.truthy = true
      · have hpush : arraySendO c.mode q "<<" [v'] { s2 with env := (E.set "%x" (.ref "Array" p)).set "%y" v' } =
            (.ok (.ref "Array" q), { s2 with env := (E.set "%x" (.ref "Array" p)).set "%y" v', heap := s2.heap.set q (.arr (vs ++ [v'])) }) := by
          simp [arraySendO, hq2, St.setHeap]
        refine ⟨.ref "Array" q, St.mk s.env s2.out (s2.heap.set q (.arr (vs ++ [v'])))
          (restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" (.ref "Array" p)).set "%y" v') :: s2.frames), ?_, rfl, ?_, ?_⟩
        · dsimp only [YB]
          rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
            yieldM, yieldO, arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1), hp, (fun s => hsplit s p x0 x1), hm1, hY2, hv', he2, Env.lookup_set_self, dispatch_array, hpush, hr0, assign_run]
        · exact (hu2.mono (fun j hj => .inl hj)).trans (HeapUpd.set (W := WQ) (.inr rfl) _)
        · simp only [hv', ite_true] at hJ2
          refine ⟨restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" (.ref "Array" p)).set "%y" v'), s2.frames, vs ++ [v'], rfl, ?_, ?_, ?_, ?_, ?_,
            by simp; omega, arrGet_set_self hql _, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ _ s.env (hJq _ _ _ (.arr (vs ++ [v'])) hJ2)
            simpa using this
      · refine ⟨.nil, St.mk s.env s2.out s2.heap
          (restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" (.ref "Array" p)).set "%y" v') :: s2.frames), ?_, rfl, ?_, ?_⟩
        · dsimp only [YB]
          rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
            yieldM, yieldO, arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1), hp, (fun s => hsplit s p x0 x1), hm1, hY2, hv', he2, Env.lookup_set_self, dispatch_array, assign_run]
        · exact hu2.mono (fun j hj => .inl hj)
        · simp only [hv', ite_false, Bool.false_eq_true] at hJ2
          refine ⟨restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" (.ref "Array" p)).set "%y" v'), s2.frames, vs, rfl, ?_, ?_, ?_, ?_, ?_,
            by omega, hq2, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ _ s.env hJ2
            simpa using this
    · right; right
      refine ⟨cl, m, rv, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
        fun E' => ⟨cl, m, rv, rfl, fun E'' => by simpa using hQ E''⟩⟩
      dsimp only [YB]
      rw [yieldBlkO_cons hF]
      simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
        yieldM, yieldO, arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1), hp, (fun s => hsplit s p x0 x1), hm1, hY2, dispatch_array, assign_run]
  obtain ⟨r, s', hrun, hcase⟩ := hpack YB S0 J' Q' (hP _ rfl) (HeapUpd.refl _ _) hJ'e hJ'h hJ'0 hstep
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  rcases hcase with ⟨v', rfl, he', hu, E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ | ⟨e, rfl, cl, m, rv, rfl, hQ⟩
  · have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
    erw [hcb]
    simp only [hr]
    refine ⟨_, _, rfl, .inl ⟨rfl, rfl, vs, hvl, hva, ?_, ?_⟩⟩
    · exact HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hu)
    · have := hJe _ _ _ st.env hJn
      simpa using this
  · have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
    erw [hcb]
    simp only [excFix_exc]
    refine ⟨_, _, rfl, .inr ⟨cl, m, rv, rfl, ?_⟩⟩
    simpa [popFrameSt] using hQ (s'.frames.headD E1)

end SpinelSem
