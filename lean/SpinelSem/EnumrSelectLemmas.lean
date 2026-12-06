import SpinelSem.ChunkMapLemmas

/-!
# 段階64: Enumerator の `to_a`・`select`・`reject`

docs/decisions/2026-12-03-enumr-select.md。Enumerator の `to_a`・`entries`・`select`・`filter`・`find_all`・`reject` は、
Enumerable の本体の `each` を `%each_pack` にしたもので、`map`（段階63）と同じく、呼び出しの前に作った結果の配列 `%r` に `<<` で足していく。

- `enumr_to_a_yieldsW`・`enumr_select_yieldsW`・`enumr_reject_yieldsW`: **一般の仕様**。`%each_pack` が結果の配列を書き換えてよい形で
  値を順に渡すなら（`ChunkYieldsW`）、渡された値（`select` はブロックの値が truthy のもの、`reject` は truthy でないもの）を順に集めた
  新しい配列を返す。`chunk` によらない形
- `RunsAtF`: 配列の中身が区切りの列を表すこと（区切りの配列は番地 `lo` 以降）。結果の配列の書き換えで変わらない
- `enumr_chunk_to_a`・`enumr_chunk_select`・`enumr_chunk_reject`: `chunk` の Enumerator の場合。`%each_pack` の仕様は
  `ChunkEachLemmas.lean` の `enumr_chunk_packF` で、渡す配列が新しい番地にあること（`ChunkPLemmas.lean` の `runRF`）を使う
-/

namespace SpinelSem


/-- Enumerator の `to_a`・`entries` の本体（Enumerable の `to_a` の `each` を `%each_pack` にしたもの）。 -/
def enumrToABody : Expr :=
  .seq (.assign enumR (.arr []))
    (.seq (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar] (enumPushE enumR (.var enumX))) (.var enumR))

theorem builtinEnumTarget_enumrToA :
    builtinEnumTarget? "Enumerator#to_a" = some (enumMethod "Enumerator" "to_a" [] [] enumrToABody, false) := by
  with_unfolding_all rfl
theorem builtinEnumTarget_enumrEntries :
    builtinEnumTarget? "Enumerator#entries" = some (enumMethod "Enumerator" "entries" [] [] enumrToABody, false) := by
  with_unfolding_all rfl

/-- Enumerator の `select`・`filter`・`find_all` の本体。 -/
def enumrSelBody (f : String) : Expr :=
  .ite .blockGiven (.seq (.assign enumR (.arr []))
    (.seq (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar]
      (.ite (.yield [.var enumX]) (enumPushE enumR (.var enumX)) .nil)) (.var enumR)))
    (enumrNewE f .nil)

theorem builtinEnumTarget_enumrSelect :
    builtinEnumTarget? "Enumerator#select&" = some (enumMethod "Enumerator" "select" [] [] (enumrSelBody "select"), true) := by
  with_unfolding_all rfl
theorem builtinEnumTarget_enumrFilter :
    builtinEnumTarget? "Enumerator#filter&" = some (enumMethod "Enumerator" "filter" [] [] (enumrSelBody "filter"), true) := by
  with_unfolding_all rfl
theorem builtinEnumTarget_enumrFindAll :
    builtinEnumTarget? "Enumerator#find_all&" = some (enumMethod "Enumerator" "find_all" [] [] (enumrSelBody "find_all"), true) := by
  with_unfolding_all rfl

/-- Enumerator の `reject` の本体。 -/
def enumrRejBody : Expr :=
  .ite .blockGiven (.seq (.assign enumR (.arr []))
    (.seq (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar]
      (.ite (.yield [.var enumX]) .nil (enumPushE enumR (.var enumX)))) (.var enumR)))
    (enumrNewE "reject" .nil)

theorem builtinEnumTarget_enumrReject :
    builtinEnumTarget? "Enumerator#reject&" = some (enumMethod "Enumerator" "reject" [] [] enumrRejBody, true) := by
  with_unfolding_all rfl


/-- **Enumerator の `to_a` の一般の仕様（2つの終わり方をまとめた形）**: `enumr_to_a_yieldsW`（`%each_pack` が正常に終わる）と `enumr_to_a_errW`
（`%each_pack` が `n` 個を渡したあと例外で止まる）を1つにまとめたもの。メソッドを開くところとブロック1回ぶんの議論は2つの場合で同じなので、
証明を共有する。`pack` は Enumerator の `%each_pack` の呼び出し（`hpk`）。前提の意味は `enumr_to_a_yieldsW` の説明を見る。 -/
theorem enumr_to_a_endW {ms : Methods} {k a n : Nat} {f : String} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (htgt : builtinEnumTarget? ("Enumerator#" ++ f) = some (enumMethod "Enumerator" f [] [] enumrToABody, false))
    (hms : NoDef ms ("Enumerator#" ++ f))
    (hpc : ¬ ("Enumerator#" ++ f) = procCallName)
    {pack : Blk → St → Outcome Value}
    (hpk : pack = fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s)
    (st : St)
    (J : Nat → List Value → St → Prop)
    (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hstep : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v → J (i + 1) (vs ++ [v]) s) :
    (ChunkYieldsW (· = h.length) pack (fun _ => True) (h ++ [.arr []]) n R →
      ∃ vs s', table ms (k + 5) ("Enumerator#" ++ f) [.ref "Enumerator" a] c st = (.ok (.ref "Array" h.length), s') ∧
        s'.env = st.env ∧ vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J n vs s') ∧
    (∀ (cl m : String) (rv : Value), ChunkErrW (· = h.length) pack (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv) →
      ∃ s', table ms (k + 5) ("Enumerator#" ++ f) [.ref "Enumerator" a] c st = (.error (.exc cl m rv), s') ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
        ∃ (vs : List Value) (e : Env) (F : List Env), vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
          J n vs { s' with env := e, frames := F }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrToABody.hasProcRet = false := by decide
  rw [table_succ]
  simp [invokeO, h1, h2, h3, hpc, htgt]
  simp only [invokeBuiltinO, invokeDefO, enumMethod, hpr, withHomeO_false]
  simp [enumrToABody, denote, selfKey, List.lookup, rubym, arrLit, allocO, enumPushE,
    selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" q), ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F vs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    vs.length = i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := st.frames }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  subst hpk
  refine ⟨fun hpack => ?_, fun cl m rv hpack => ?_⟩
  all_goals
    have hres := hpack
      (yieldBlkO [enumX] [enumX, enumY, cmpVar] ((do
        let __do_lift ← var "%r"
        let __do_lift_1 ← denoteArgs (table ms (k + 4)) [Expr.var enumX]
        dispatch (table ms (k + 4)) __do_lift "<<" __do_lift_1 : RubyM Value) c))
      (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) J' trivial (HeapUpd.refl _ _)
      (fun i s e ⟨E, F, vs, hF, h1, h3, h4, h5, h6, h7, hJ⟩ => ⟨E, F, vs, hF, h1, h3, h4, h5, h6, h7, hJe _ _ _ e hJ⟩)
      (fun i s t ⟨E, F, vs, hF, h1, h3, h4, h5, h6, h7, hJ⟩ =>
        ⟨E, F, vs, hF, h1, h3, h4, h5, h6, arrGet_append_list h7 t, hJh _ _ _ t hJ⟩)
      hJ'0 (by
        intro i hi s v ⟨E, F, vs, hF, hr, hx, hy, hc, hvl, hva, hJs⟩ hus hR
        have hus' : HeapUpd (fun j => st.heap.length ≤ j) st.heap s.heap :=
          HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hus)
        have hJ2 : J (i + 1) (vs ++ [v]) { s with frames := st.frames } := hstep i hi vs _ v hJs hus' (arrGet_lt hva) hR
        have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" q := by
          rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
        have hql : q < s.heap.length := arrGet_lt hva
        have hpush : arraySendO c.mode q "<<" [v] { s with env := E.set "%x" v, frames := F } =
            (.ok (.ref "Array" q), { s with env := E.set "%x" v, frames := F, heap := s.heap.set q (.arr (vs ++ [v])) }) := by
          simp [arraySendO, hva, St.setHeap]
        refine ⟨.ref "Array" q, St.mk s.env s.out (s.heap.set q (.arr (vs ++ [v])))
          (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: F), ?_, rfl, ?_, ?_⟩
        · rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
            Env.lookup_set_self, dispatch_array, hpush]
        · exact HeapUpd.set (W := (· = st.heap.length)) rfl _
        · refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), F, vs ++ [v], rfl, ?_, ?_, ?_, ?_,
            by simp [hvl], arrGet_set_self hql _, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp
          · simp
          · simp
          · have := hJe _ _ _ s.env (hJq _ _ _ (.arr (vs ++ [v])) hJ2)
            simpa using this)
  · obtain ⟨r, s', hrun, he', hu, E, F, vs, hF, hr, hx, hy, hc, hvl, hva, hJn⟩ := hres
    have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [hr]
    refine ⟨vs, _, rfl, rfl, hvl, hva, ?_, ?_⟩
    · exact HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hu)
    · have := hJe _ _ _ st.env hJn
      simpa using this
  · obtain ⟨s', hrun, hu, e, F', E, F, vs, hF, hr, hx, hy, hc, hvl, hva, hJn⟩ := hres
    have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [excFix_exc]
    refine ⟨_, rfl, heapUpd_alloc_mono hu, vs, hvl, by simpa [popFrameSt] using hva, e, st.frames, by simpa [popFrameSt] using hJn⟩

theorem enumr_to_a_yieldsW {ms : Methods} {k a n : Nat} {f : String} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (htgt : builtinEnumTarget? ("Enumerator#" ++ f) = some (enumMethod "Enumerator" f [] [] enumrToABody, false))
    (hms : NoDef ms ("Enumerator#" ++ f)) (hpc : ¬ ("Enumerator#" ++ f) = procCallName)
    (hpack : ChunkYieldsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R)
    (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hstep : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v → J (i + 1) (vs ++ [v]) s) :
    ∃ vs s', table ms (k + 5) ("Enumerator#" ++ f) [.ref "Enumerator" a] c st = (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J n vs s' :=
  (enumr_to_a_endW htgt hms hpc rfl st J hst hJe hJh hJq hJ0 hstep).1 hpack

/-- **enumr_select_endW の、ブロックが決まった番地を書き換えてよい形**（段階110）: ブロックは呼び出しの前からある番地 `W0` を書き換えてよい
（たとえば同じ Enumerator の `next` を呼ぶブロックは Enumerator の位置を書き換える）。`%each_pack` は `W0` と結果の配列（番地 `h.length`）を
書き換えてよい形で、呼ぶときの状態の前提 `P` のもとで値を渡すとする（`P` はヒープだけで決まる、結果の配列を作った直後に成り立つもの）。
`enumr_select_endW`（`W0` が空で `P` が自明な形）はその系。`enumr_map_endWM` と同じ形。 -/
theorem enumr_select_endWM {ms : Methods} {k a n : Nat} {f : String} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
    {pack : Blk → St → Outcome Value}
    (hpk : pack = fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s)
    {W0 : Nat → Prop} {P : St → Prop}
    (hW0 : ∀ j, W0 j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then vs ++ [v] else vs) s') :
    (ChunkYieldsW (fun j => W0 j ∨ j = h.length) pack P (h ++ [.arr []]) n R →
      ∃ vs s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok (.ref "Array" h.length), s') ∧
        s'.env = st.env ∧ vs.length ≤ n ∧ arrGet s'.heap h.length = some vs ∧
        HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∧
    (∀ (cl m : String) (rv : Value), ChunkErrW (fun j => W0 j ∨ j = h.length) pack P (h ++ [.arr []]) n R (.exc cl m rv) →
      ∃ s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st =
          (.error (.exc cl m rv), s') ∧
        HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ ∃ (vs : List Value) (e : Env) (F : List Env), J n vs { s' with env := e, frames := F }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : (enumrSelBody f).hasProcRet = false := by
    simp [enumrSelBody, enumrNewE, outOfModelE, enumPushE, Expr.hasProcRet, Expr.hasProcRetList]
  rw [table_succ]
  simp [invokeO, h1, h2, h3, hpc, htgt]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [enumrSelBody, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO, enumPushE,
    Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, withHomeO,
    selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" q), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F vs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    vs.length ≤ i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := F }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  let WQ : Nat → Prop := fun j => W0 j ∨ j = st.heap.length
  have hq0 : ¬ W0 q := fun h => Nat.lt_irrefl _ (hW0 _ h)
  subst hpk
  refine ⟨fun hpack => ?_, fun cl m rv hpack => ?_⟩
  all_goals
    have hres := hpack
      (yieldBlkO [enumX] [enumX, enumY, cmpVar] ((denoteArgs (table ms (k + 4)) [Expr.var enumX] >>= fun x => do
          let __do_lift ← yieldM x
          if __do_lift.truthy = true then do
              let __do_lift ← var "%r"
              let __do_lift_1 ← denoteArgs (table ms (k + 4)) [Expr.var enumX]
              dispatch (table ms (k + 4)) __do_lift "<<" __do_lift_1
            else pure Value.nil : RubyM Value) { c with blk := some Y }))
      (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) J' (hP _ rfl) (HeapUpd.refl _ _)
      (fun i s e ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ => ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJe _ _ _ e hJ⟩)
      (fun i s t ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ =>
        ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, arrGet_append_list h7 t, hJh _ _ _ t hJ⟩)
      hJ'0 (by
        intro i hi s v ⟨E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJs⟩ hus hR
        have hus' : HeapUpd (fun j => W0 j ∨ st.heap.length ≤ j) st.heap s.heap :=
          HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hus)
        have hJ1 : J i vs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs
        obtain ⟨v', s2, hY2, he2, hu2, hJ2⟩ := hY i hi vs _ v hJ1 hus' (arrGet_lt hva) hR
        have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
          rw [lookup_set_ne _ _ (by decide)]; exact hm
        have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" q := by
          rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
        have hq2 : arrGet s2.heap q = some vs := hu2.arrGet hq0 hva
        have hql : q < s2.heap.length := arrGet_lt hq2
        simp at he2
        by_cases hv' : v'.truthy = true
        · have hpush : arraySendO c.mode q "<<" [v] s2 =
              (.ok (.ref "Array" q), { s2 with heap := s2.heap.set q (.arr (vs ++ [v])) }) := by
            simp [arraySendO, hq2, St.setHeap]
          refine ⟨.ref "Array" q, St.mk s.env s2.out (s2.heap.set q (.arr (vs ++ [v])))
            (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
          · rw [yieldBlkO_cons hF]
            simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
              yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self, dispatch_array, hpush]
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
          · rw [yieldBlkO_cons hF]
            simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, 
              yieldM, yieldO, hm1, hY2, hv', he2]
          · exact hu2.mono (fun j hj => .inl hj)
          · simp only [hv'] at hJ2
            refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs, rfl, ?_, ?_, ?_, ?_, ?_,
              by omega, hq2, ?_⟩
            all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
            · simp [lookup_set_ne, hr]
            · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
            · simp
            · simp
            · simp
            · have := hJe _ _ _ s.env hJ2
              simpa using this)
  · obtain ⟨r, s', hrun, he', hu, E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ := hres
    have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [hr]
    refine ⟨vs, _, rfl, rfl, hvl, hva, ?_, ?_⟩
    · exact HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hu)
    · have := hJe _ _ _ st.env hJn
      simpa using this
  · obtain ⟨s', hrun, hu, e, F', E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ := hres
    have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [excFix_exc]
    refine ⟨_, rfl, HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hu), vs, e, F, by simpa [popFrameSt] using hJn⟩

/-- **Enumerator の `select` の一般の仕様（2つの終わり方をまとめた形）**: `enumr_select_yieldsW`（`%each_pack` が正常に終わる）と `enumr_select_errW`
（`%each_pack` が `n` 個を渡したあと例外で止まる）を1つにまとめたもの。メソッドを開くところとブロック1回ぶんの議論は2つの場合で同じなので、
証明を共有する。`pack` は Enumerator の `%each_pack` の呼び出し（`hpk`）。前提の意味は `enumr_select_yieldsW` の説明を見る。
ブロックが決まった番地を書き換えてよい形 `enumr_select_endWM`（段階110）の系。 -/
theorem enumr_select_endW {ms : Methods} {k a n : Nat} {f : String} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
    {pack : Blk → St → Outcome Value}
    (hpk : pack = fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs ++ [v] else vs) s') :
    (ChunkYieldsW (· = h.length) pack (fun _ => True) (h ++ [.arr []]) n R →
      ∃ vs s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok (.ref "Array" h.length), s') ∧
        s'.env = st.env ∧ vs.length ≤ n ∧ arrGet s'.heap h.length = some vs ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J n vs s') ∧
    (∀ (cl m : String) (rv : Value), ChunkErrW (· = h.length) pack (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv) →
      ∃ s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st =
          (.error (.exc cl m rv), s') ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ ∃ (vs : List Value) (e : Env) (F : List Env), J n vs { s' with env := e, frames := F }) := by
  have hY' : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => False ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v → ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd (fun _ => False) s.heap s'.heap ∧ J (i + 1) (if v'.truthy then vs ++ [v] else vs) s' := by
    intro i hi vs s v hJ hu hl hR
    obtain ⟨v', s', h1, h2, ht, h4⟩ := hY i hi vs s v hJ (hu.mono (fun j hj => by simpa using hj)) hl hR
    exact ⟨v', s', h1, h2, heapUpd_false_iff.2 ht, h4⟩
  have hgen := enumr_select_endWM htgt hms hpc (W0 := fun _ => False) (P := fun _ => True) (hpk := hpk) (fun _ h => h.elim) (fun _ _ => trivial)
    Y st J hst hJe hJh hJq hJ0 hY'
  have hW : (fun j => False ∨ j = h.length) = (· = h.length) := by funext j; simp
  rw [hW] at hgen
  have hm : ∀ H, HeapUpd (fun j => False ∨ h.length ≤ j) h H → HeapUpd (fun j => h.length ≤ j) h H :=
    fun H hu => hu.mono (fun j hj => by simpa using hj)
  refine ⟨fun hpack => ?_, fun cl m rv hpack => ?_⟩
  · obtain ⟨vs, s', h1, h2, h3, h4, h5, h6⟩ := hgen.1 hpack
    exact ⟨vs, s', h1, h2, h3, h4, hm _ h5, h6⟩
  · obtain ⟨s', h1, h2, h3⟩ := hgen.2 cl m rv hpack
    exact ⟨s', h1, hm _ h2, h3⟩

theorem enumr_select_yieldsW {ms : Methods} {k a n : Nat} {f : String} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
    (hpack : ChunkYieldsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs ++ [v] else vs) s') :
    ∃ vs s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length ≤ n ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J n vs s' :=
  (enumr_select_endW htgt hms hpc rfl Y st J hst hJe hJh hJq hJ0 hY).1 hpack

/-- **enumr_reject_endW の、ブロックが決まった番地を書き換えてよい形**（段階110）: ブロックは呼び出しの前からある番地 `W0` を書き換えてよい
（たとえば同じ Enumerator の `next` を呼ぶブロックは Enumerator の位置を書き換える）。`%each_pack` は `W0` と結果の配列（番地 `h.length`）を
書き換えてよい形で、呼ぶときの状態の前提 `P` のもとで値を渡すとする（`P` はヒープだけで決まる、結果の配列を作った直後に成り立つもの）。
`enumr_reject_endW`（`W0` が空で `P` が自明な形）はその系。`enumr_map_endWM` と同じ形。 -/
theorem enumr_reject_endWM {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#reject&")
    {pack : Blk → St → Outcome Value}
    (hpk : pack = fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s)
    {W0 : Nat → Prop} {P : St → Prop}
    (hW0 : ∀ j, W0 j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then vs else vs ++ [v]) s') :
    (ChunkYieldsW (fun j => W0 j ∨ j = h.length) pack P (h ++ [.arr []]) n R →
      ∃ vs s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok (.ref "Array" h.length), s') ∧
        s'.env = st.env ∧ vs.length ≤ n ∧ arrGet s'.heap h.length = some vs ∧
        HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∧
    (∀ (cl m : String) (rv : Value), ChunkErrW (fun j => W0 j ∨ j = h.length) pack P (h ++ [.arr []]) n R (.exc cl m rv) →
      ∃ s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.error (.exc cl m rv), s') ∧
        HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ ∃ (vs : List Value) (e : Env) (F : List Env), J n vs { s' with env := e, frames := F }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrRejBody.hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrReject]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [enumrRejBody, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO, enumPushE,
    Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, withHomeO,
    selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" q), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F vs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    vs.length ≤ i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := F }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  let WQ : Nat → Prop := fun j => W0 j ∨ j = st.heap.length
  have hq0 : ¬ W0 q := fun h => Nat.lt_irrefl _ (hW0 _ h)
  subst hpk
  refine ⟨fun hpack => ?_, fun cl m rv hpack => ?_⟩
  all_goals
    have hres := hpack
      (yieldBlkO [enumX] [enumX, enumY, cmpVar] ((denoteArgs (table ms (k + 4)) [Expr.var enumX] >>= fun x => do
          let __do_lift ← yieldM x
          if __do_lift.truthy = true then pure Value.nil else do
              let __do_lift ← var "%r"
              let __do_lift_1 ← denoteArgs (table ms (k + 4)) [Expr.var enumX]
              dispatch (table ms (k + 4)) __do_lift "<<" __do_lift_1 : RubyM Value) { c with blk := some Y }))
      (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) J' (hP _ rfl) (HeapUpd.refl _ _)
      (fun i s e ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ => ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJe _ _ _ e hJ⟩)
      (fun i s t ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ =>
        ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, arrGet_append_list h7 t, hJh _ _ _ t hJ⟩)
      hJ'0 (by
        intro i hi s v ⟨E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJs⟩ hus hR
        have hus' : HeapUpd (fun j => W0 j ∨ st.heap.length ≤ j) st.heap s.heap :=
          HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hus)
        have hJ1 : J i vs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs
        obtain ⟨v', s2, hY2, he2, hu2, hJ2⟩ := hY i hi vs _ v hJ1 hus' (arrGet_lt hva) hR
        have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
          rw [lookup_set_ne _ _ (by decide)]; exact hm
        have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" q := by
          rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
        have hq2 : arrGet s2.heap q = some vs := hu2.arrGet hq0 hva
        have hql : q < s2.heap.length := arrGet_lt hq2
        simp at he2
        by_cases hv' : v'.truthy = false
        · have hpush : arraySendO c.mode q "<<" [v] s2 =
              (.ok (.ref "Array" q), { s2 with heap := s2.heap.set q (.arr (vs ++ [v])) }) := by
            simp [arraySendO, hq2, St.setHeap]
          refine ⟨.ref "Array" q, St.mk s.env s2.out (s2.heap.set q (.arr (vs ++ [v])))
            (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
          · rw [yieldBlkO_cons hF]
            simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
              yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self, dispatch_array, hpush]
          · exact (hu2.mono (fun j hj => .inl hj)).trans (HeapUpd.set (W := WQ) (.inr rfl) _)
          · simp only [hv'] at hJ2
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
        · have hv'' : v'.truthy = true := by simpa using hv'
          refine ⟨.nil, St.mk s.env s2.out s2.heap
            (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
          · rw [yieldBlkO_cons hF]
            simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, 
              yieldM, yieldO, hm1, hY2, hv'', he2]
          · exact hu2.mono (fun j hj => .inl hj)
          · simp only [hv'', ite_true] at hJ2
            refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs, rfl, ?_, ?_, ?_, ?_, ?_,
              by omega, hq2, ?_⟩
            all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
            · simp [lookup_set_ne, hr]
            · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
            · simp
            · simp
            · simp
            · have := hJe _ _ _ s.env hJ2
              simpa using this)
  · obtain ⟨r, s', hrun, he', hu, E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ := hres
    have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [hr]
    refine ⟨vs, _, rfl, rfl, hvl, hva, ?_, ?_⟩
    · exact HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hu)
    · have := hJe _ _ _ st.env hJn
      simpa using this
  · obtain ⟨s', hrun, hu, e, F', E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ := hres
    have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [excFix_exc]
    refine ⟨_, rfl, HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hu), vs, e, F, by simpa [popFrameSt] using hJn⟩

/-- **Enumerator の `reject` の一般の仕様（2つの終わり方をまとめた形）**: `enumr_reject_yieldsW`（`%each_pack` が正常に終わる）と `enumr_reject_errW`
（`%each_pack` が `n` 個を渡したあと例外で止まる）を1つにまとめたもの。メソッドを開くところとブロック1回ぶんの議論は2つの場合で同じなので、
証明を共有する。`pack` は Enumerator の `%each_pack` の呼び出し（`hpk`）。前提の意味は `enumr_reject_yieldsW` の説明を見る。
ブロックが決まった番地を書き換えてよい形 `enumr_reject_endWM`（段階110）の系。 -/
theorem enumr_reject_endW {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#reject&")
    {pack : Blk → St → Outcome Value}
    (hpk : pack = fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs else vs ++ [v]) s') :
    (ChunkYieldsW (· = h.length) pack (fun _ => True) (h ++ [.arr []]) n R →
      ∃ vs s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok (.ref "Array" h.length), s') ∧
        s'.env = st.env ∧ vs.length ≤ n ∧ arrGet s'.heap h.length = some vs ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J n vs s') ∧
    (∀ (cl m : String) (rv : Value), ChunkErrW (· = h.length) pack (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv) →
      ∃ s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.error (.exc cl m rv), s') ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ ∃ (vs : List Value) (e : Env) (F : List Env), J n vs { s' with env := e, frames := F }) := by
  have hY' : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => False ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v → ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd (fun _ => False) s.heap s'.heap ∧ J (i + 1) (if v'.truthy then vs else vs ++ [v]) s' := by
    intro i hi vs s v hJ hu hl hR
    obtain ⟨v', s', h1, h2, ht, h4⟩ := hY i hi vs s v hJ (hu.mono (fun j hj => by simpa using hj)) hl hR
    exact ⟨v', s', h1, h2, heapUpd_false_iff.2 ht, h4⟩
  have hgen := enumr_reject_endWM hms (W0 := fun _ => False) (P := fun _ => True) (hpk := hpk) (fun _ h => h.elim) (fun _ _ => trivial)
    Y st J hst hJe hJh hJq hJ0 hY'
  have hW : (fun j => False ∨ j = h.length) = (· = h.length) := by funext j; simp
  rw [hW] at hgen
  have hm : ∀ H, HeapUpd (fun j => False ∨ h.length ≤ j) h H → HeapUpd (fun j => h.length ≤ j) h H :=
    fun H hu => hu.mono (fun j hj => by simpa using hj)
  refine ⟨fun hpack => ?_, fun cl m rv hpack => ?_⟩
  · obtain ⟨vs, s', h1, h2, h3, h4, h5, h6⟩ := hgen.1 hpack
    exact ⟨vs, s', h1, h2, h3, h4, hm _ h5, h6⟩
  · obtain ⟨s', h1, h2, h3⟩ := hgen.2 cl m rv hpack
    exact ⟨s', h1, hm _ h2, h3⟩

theorem enumr_reject_yieldsW {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#reject&")
    (hpack : ChunkYieldsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs else vs ++ [v]) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length ≤ n ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J n vs s' :=
  (enumr_reject_endW hms rfl Y st J hst hJe hJh hJq hJ0 hY).1 hpack

/-! ### 区切りの配列を並べた配列（`to_a`・`select` の結果の中身） -/

/-- ヒープ `H` で、配列の中身 `vs` が区切りの列 `runs` を表す: `j` 番目は、番地 `lo` 以降にある配列 `[キー, 区切りの配列]`。 -/
def RunsAtF (lo : Nat) (H : Heap) (vs : List Value) (runs : List (Value × List Value)) : Prop :=
  vs.length = runs.length ∧ ∀ j (hj : j < vs.length) (hj' : j < runs.length), ∃ q r, vs[j] = .ref "Array" q ∧ lo ≤ q ∧ lo ≤ r ∧
    arrGet H q = some [runs[j].1, .ref "Array" r] ∧ arrGet H r = some runs[j].2

theorem RunsAtF.append {lo : Nat} {H : Heap} {vs : List Value} {runs : List (Value × List Value)}
    (h : RunsAtF lo H vs runs) (t : Heap) : RunsAtF lo (H ++ t) vs runs := by
  refine ⟨h.1, fun j hj hj' => ?_⟩
  obtain ⟨q, r, h1, h2, h3, h4, h5⟩ := h.2 j hj hj'
  exact ⟨q, r, h1, h2, h3, arrGet_append_list h4 t, arrGet_append_list h5 t⟩

theorem RunsAtF.set_lt {lo : Nat} {H : Heap} {vs : List Value} {runs : List (Value × List Value)} {x : Nat}
    (h : RunsAtF lo H vs runs) (hx : x < lo) (o : HeapObj) : RunsAtF lo (H.set x o) vs runs := by
  refine ⟨h.1, fun j hj hj' => ?_⟩
  obtain ⟨q, r, h1, h2, h3, h4, h5⟩ := h.2 j hj hj'
  exact ⟨q, r, h1, h2, h3, by rw [arrGet_set_ne (by omega)]; exact h4, by rw [arrGet_set_ne (by omega)]; exact h5⟩

theorem RunsAtF.snoc {lo : Nat} {H : Heap} {vs : List Value} {runs rs : List (Value × List Value)} {i : Nat} {v : Value}
    (h : RunsAtF lo H vs rs) (hv : runRF lo runs i H v) :
    RunsAtF lo H (vs ++ [v]) (rs ++ [runs[i]'(hv.1)]) := by
  obtain ⟨hi, q, r, h1, h2, h3, h4, h5⟩ := hv
  refine ⟨by simp [h.1], fun j hj hj' => ?_⟩
  by_cases hjl : j < vs.length
  · have hjr : j < rs.length := by rw [← h.1]; exact hjl
    obtain ⟨q', r', g1, g2, g3, g4, g5⟩ := h.2 j hjl hjr
    refine ⟨q', r', by rw [List.getElem_append_left hjl]; exact g1, g2, g3, ?_, ?_⟩
    · rw [List.getElem_append_left hjr]; exact g4
    · rw [List.getElem_append_left hjr]; exact g5
  · have hji : j = vs.length := by simp at hj; omega
    have hjr : j = rs.length := by rw [hji, h.1]
    refine ⟨q, r, ?_, h2, h3, ?_, ?_⟩
    · rw [List.getElem_append_right (by omega)]; simp [hji, h1]
    · rw [List.getElem_append_right (by omega)]; simp [hjr, h4]
    · rw [List.getElem_append_right (by omega)]; simp [hjr, h5]


/-! ### `chunk` の Enumerator の `select`・`reject`・`to_a` -/

/-- **`chunk` の Enumerator の `to_a`・`entries`**: 区切り `[キー, 要素の配列]` を順に集めた新しい配列を返す。中身の配列は
呼び出しの中で新しく作ったもの（番地は `h.length` より後）。呼び出す前からある番地は変えない。 -/
theorem enumr_chunk_to_a {ms : Methods} {k a w b p : Nat} {f : String} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (htgt : builtinEnumTarget? ("Enumerator#" ++ f) = some (enumMethod "Enumerator" f [] [] enumrToABody, false))
    (hms : NoDef ms ("Enumerator#" ++ f)) (hpc : ¬ ("Enumerator#" ++ f) = procCallName)
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) (st : St) (hst : st.heap = h) :
    ∃ vs s', table ms (k + 5) ("Enumerator#" ++ f) [.ref "Enumerator" a] c st = (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ arrGet s'.heap h.length = some vs ∧
      RunsAtF (h.length + 1) s'.heap vs (chunkRuns (ks.zip ys)) ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hpack := enumr_chunk_packF (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hplain
  obtain ⟨vs, s', hrun, he, hvl, hva, hu, ho, hR⟩ := enumr_to_a_yieldsW htgt hms hpc hpack st
    (fun i vs s => s.out = st.out ∧ RunsAtF (h.length + 1) s.heap vs ((chunkRuns (ks.zip ys)).take i)) hst
    (fun _ _ _ _ h => h) (fun _ _ _ t ⟨ho, hr⟩ => ⟨ho, hr.append t⟩) (fun _ _ _ o ⟨ho, hr⟩ => ⟨ho, hr.set_lt (by omega) o⟩)
    ⟨rfl, by simp [RunsAtF]⟩ (fun i hi vs s v ⟨ho, hr⟩ _ _ hv => ⟨ho, by rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]; exact hr.snoc hv⟩)
  refine ⟨vs, s', hrun, he, ho, hva, ?_, hu⟩
  rwa [List.take_of_length_le (Nat.le_refl _)] at hR

/-- **`chunk` の Enumerator の `select`・`filter`・`find_all`**: 区切り `[キー, 要素の配列]` のうち、ブロックの値が truthy に
なるものを順に集めた新しい配列を返す。ブロックの値は `g`（区切りごとに決まる）で、ブロックは状態の不変条件 `I` を保ち、
ヒープの末尾に足すだけのものとする。 -/
theorem enumr_chunk_select {ms : Methods} {k a w b p : Nat} {f : String} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {g : Value × List Value → Bool}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (chunkRuns (ks.zip ys)).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkRuns (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧
        v'.truthy = g (chunkRuns (ks.zip ys))[i]) :
    ∃ vs s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      RunsAtF (h.length + 1) s'.heap vs ((chunkRuns (ks.zip ys)).filter g) ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hpack := enumr_chunk_packF (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hplain
  obtain ⟨vs, s', hrun, he, -, hva, hu, hI, hR⟩ := enumr_select_yieldsW htgt hms hpc hpack Y st
    (fun i vs s => I s ∧ RunsAtF (h.length + 1) s.heap vs (((chunkRuns (ks.zip ys)).take i).filter g)) hst
    (fun _ _ _ e ⟨hi, hr⟩ => ⟨hIe _ e hi, hr⟩) (fun _ _ _ t ⟨hi, hr⟩ => ⟨hIh _ t hi, hr.append t⟩)
    (fun _ _ _ o ⟨hi, hr⟩ => ⟨hIq _ o hi, hr.set_lt (by omega) o⟩)
    ⟨hI0, by simp [RunsAtF]⟩ (by
      intro i hi vs s v ⟨hIs, hr⟩ hus hlt hv
      obtain ⟨v', s', hy, he, ⟨t, ht⟩, hI', hg⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, he, ⟨t, ht⟩, hI', ?_⟩
      have hi2 : i < (chunkRuns (ks.zip ys)).length := hi
      rw [ht, List.take_add_one, List.getElem?_eq_getElem hi2, Option.toList_some, List.filter_append]
      rw [hg]
      by_cases hgi : g (chunkRuns (ks.zip ys))[i] = true
      · simp only [hgi, ite_true, List.filter_cons, List.filter_nil]
        exact (hr.snoc hv).append t
      · simp only [hgi, List.filter_cons, List.filter_nil]
        simpa using hr.append t)
  refine ⟨vs, s', hrun, he, hI, hva, ?_, hu⟩
  rwa [List.take_of_length_le (Nat.le_refl _)] at hR

/-- **`chunk` の Enumerator の `reject`**: ブロックの値が truthy にならない区切りを順に集めた新しい配列を返す。 -/
theorem enumr_chunk_reject {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {g : Value × List Value → Bool}
    (hms : NoDef ms "Enumerator#reject&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (chunkRuns (ks.zip ys)).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkRuns (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧
        v'.truthy = g (chunkRuns (ks.zip ys))[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      RunsAtF (h.length + 1) s'.heap vs ((chunkRuns (ks.zip ys)).filter (fun r => !g r)) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hpack := enumr_chunk_packF (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hplain
  obtain ⟨vs, s', hrun, he, -, hva, hu, hI, hR⟩ := enumr_reject_yieldsW hms hpack Y st
    (fun i vs s => I s ∧ RunsAtF (h.length + 1) s.heap vs (((chunkRuns (ks.zip ys)).take i).filter (fun r => !g r))) hst
    (fun _ _ _ e ⟨hi, hr⟩ => ⟨hIe _ e hi, hr⟩) (fun _ _ _ t ⟨hi, hr⟩ => ⟨hIh _ t hi, hr.append t⟩)
    (fun _ _ _ o ⟨hi, hr⟩ => ⟨hIq _ o hi, hr.set_lt (by omega) o⟩)
    ⟨hI0, by simp [RunsAtF]⟩ (by
      intro i hi vs s v ⟨hIs, hr⟩ hus hlt hv
      obtain ⟨v', s', hy, he, ⟨t, ht⟩, hI', hg⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, he, ⟨t, ht⟩, hI', ?_⟩
      have hi2 : i < (chunkRuns (ks.zip ys)).length := hi
      rw [ht, List.take_add_one, List.getElem?_eq_getElem hi2, Option.toList_some, List.filter_append]
      rw [hg]
      by_cases hgi : g (chunkRuns (ks.zip ys))[i] = true
      · simp only [hgi, ite_true, List.filter_cons, List.filter_nil, Bool.not_true]
        simpa using hr.append t
      · simp only [hgi, List.filter_cons, List.filter_nil]
        simp at hgi
        simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
        exact (hr.snoc hv).append t)
  refine ⟨vs, s', hrun, he, hI, hva, ?_, hu⟩
  rwa [List.take_of_length_le (Nat.le_refl _)] at hR


/-! ### 仕様の証明で使う小さな補題 -/

/-- 2つの引数 `|a, b|` のブロック（本体 `body`）の1回: 区切りの組の配列を分解して受け取り、本体の値を返す
（段階63 の `Specs/ChunkMap.lean` の `pair_blk_step` を、メソッド表によらない補題にしたもの）。 -/
theorem chunk_pair_blk_step {pa pb : String} {body : RubyM Value} (c : Ctx) {s : St} {E : Env} {F : List Env}
    {q : Nat} {kv rv w : Value} {H' : Heap} (hF : s.frames = E :: F) (ha : List.lookup pa E = none) (hb : List.lookup pb E = none)
    (hq : arrGet s.heap q = some [kv, rv])
    (hbody : body c { s with env := (E.set pa kv).set pb rv, frames := F } =
      (.ok w, { s with env := (E.set pa kv).set pb rv, frames := F, heap := H' })) :
    ∃ E', yieldBlkO [pa, pb] [pa, pb] (body c) [.ref "Array" q] s = (.ok w, { s with heap := H', frames := E' :: F }) ∧
      List.lookup pa E' = none ∧ List.lookup pb E' = none ∧ ∀ z, z ≠ pa → z ≠ pb → List.lookup z E' = List.lookup z E := by
  refine ⟨restoreVars E [pa, pb] ((E.set pa kv).set pb rv), ?_, ?_, ?_, ?_⟩
  · rw [yieldBlkO_cons hF]
    simp [bindParams, yieldArgs, hq, hbody, handleO, retToO, excO]
  · exact restoreVars_lookup_none _ ha _ (.inr (by simp))
  · exact restoreVars_lookup_none _ hb _ (.inr (by simp))
  · intro z hza hzb
    rw [restoreVars_lookup_notin _ (by simp [hza, hzb]), lookup_set_ne _ _ hzb, lookup_set_ne _ _ hza]

/-- `x.even?` を本体にした Proc を Integer で呼ぶ: 状態を変えずに偶奇を返す（メソッド表によらない形）。 -/
theorem even_proc_call_of {ms : Methods} (hms : NoDef ms procCallName) {k' L : Nat} {P0 : Env} {c' : Ctx} {s : St} {n : Int}
    (hh : s.heap[L]? = some (.proc false ["x"] ((Expr.var "x").send "even?" []) P0)) :
    table ms (k' + 1) procCallName [.ref "Proc" L, .int n] c' s = (.ok (.bool (n % 2 == 0)), s) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hb : denote (table ms k') ((Expr.var "x").send "even?" []) c'
      { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) } =
      (.ok (.bool (n % 2 == 0)), { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) }) := by
    rw [yieldArgs_one]
    simp [denote, rubym, bindParams, var_run, Env.lookup_set_self, dispatch, dispatchO, primSendO, evalSend_even, liftE,
      denoteArgs_nil]
    intro h; exact absurd h (by simp [Value.className, isBuiltinMethod, builtinMethodNames])
  rw [table_proc_call h1 h2 h3 hh hb]


end SpinelSem
