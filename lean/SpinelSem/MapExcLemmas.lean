import SpinelSem.PartitionLemmas
import SpinelSem.TmpWriteProtocol

/-!
# ブロックが例外で抜ける Enumerator の `map`

docs/decisions/2026-12-06-map-exc.md。

- `ChunkStopsE`（`YieldProtocol.lean`）: `%each_pack` などの、ブロックが `break` か例外で抜けてよい形。`ChunkStopsW` はその系
- `aseq_enum_chunkStopsE`（`AseqSelfLemmas.lean`）: ArithmeticSequence の `%each_pack` はこの形を満たす（内部の配列の `%aseq_y` の
  `arr_aseq_y_stopsE` と、受け渡しの段 `chunkStopsE_layer`）
- `arr_enum_stopsE`・`range_enum_stopsE`: 配列・Range の `each` の Enumerator の `%each_pack` も満たす（
  `arr_enum_chunkStopsE`・`range_enum_chunkStopsE` を言い直したもの）
- `enumr_map_stopsE`: **ブロックが例外で抜けてよい Enumerator の `map` の一般の仕様**。ブロックがどれも値を返せば値を集めた
  新しい配列を返し、どこかで例外で抜ければ `map` も同じ例外で止まる（たとえば先に1つ `next` した Enumerator の
  `e.map { |x| x * e.next }` は、最後の回の `e.next` が起こす StopIteration で止まる）
- `enumr_map_stopsE_TX`: 値を1つ渡す Enumerator の `map` で、`%each_pack` が回しているあいだだけ番地 `T` を書き換え、利用者のブロックが
  `break`・例外で抜けてもよい形（`ChunkStopsETX`。Hash の `each_slice`・`each_cons` の Enumerator。docs/decisions/2026-12-09-map-one-etx.md）。
  `enumr_map_stopsE` はその系
- `enumr_map_stopsE_twoT`: 値を2つ渡す Enumerator の `map` で、`%each_pack` が回しているあいだだけ番地 `T` を書き換えてよい形
  （`ChunkStopsET`。Hash の `each_with_object` の Enumerator。docs/decisions/2026-12-09-hash-ewo-map-pred.md）。
  `enumr_map_stopsE_two` はその `T` が空の形
- `enumr_map_stopsE_twoTB`: 利用者のブロックが `break` で抜けてもよく、`%each_pack` が `ChunkStopsETB` の形
  （docs/decisions/2026-12-09-map-select-break.md）。`enumr_map_stopsE_twoT` はその系
-/

namespace SpinelSem

/-- **配列の `each` の Enumerator の `each`・`%each_pack` は `ChunkStopsE` を満たす**: `arr_enum_chunkStopsE` を述語の形で言い直したもの。 -/
theorem arr_enum_stopsE {g : String} (hg : g = "Enumerator#%each_pack" ∨ g = "Enumerator#each") {W : Nat → Prop}
    {ms : Methods} {k a b : Nat} {ys : List Value} {c : Ctx} {h : Heap}
    (hmsg : NoDef ms (blockName g)) (hbW : ¬ W b) (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 2) (blockName g) [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => ArrEnumRecv s.heap a b) h ys.length (seqR ys) := by
  intro y st J Q hP hst hJ _ h0 hy
  exact arr_enum_chunkStopsE hg hmsg hbW ha hfuel y st J Q hP hst hJ h0 (fun i hi s v hJs hu hR =>
    (hy i hi s v hJs hu hR).imp id (Or.imp (fun ⟨d, w, s', h1, _, h3⟩ => ⟨d, w, s', h1, h3⟩) id))

/-- **Range の `each` の Enumerator の `each`・`%each_pack` は `ChunkStopsE` を満たす**: `range_enum_chunkStopsE` を述語の形で
言い直したもの。 -/
theorem range_enum_stopsE {g : String} (hg : g = "Enumerator#%each_pack" ∨ g = "Enumerator#each") {W : Nat → Prop}
    {ms : Methods} {k a : Nat} {lo up : Int} {x : Bool} {c : Ctx} {h : Heap}
    (hmsg : NoDef ms (blockName g)) (hfuel : rangeLen lo up x < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 2) (blockName g) [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => EnumRecv s.heap a (.range lo up x)) h (rangeVals lo up x).length (seqR (rangeVals lo up x)) := by
  intro y st J Q hP hst hJ _ h0 hy
  have := range_enum_chunkStopsE (k := k) hg hmsg hfuel y st J Q hP hst hJ h0 (fun i hi s v hJs hu hR =>
    (hy i (by simpa using hi) s v hJs hu hR).imp id (Or.imp (fun ⟨d, w, s', h1, _, h3⟩ => ⟨d, w, s', h1, h3⟩) id))
  simpa using this

/-- **値を1つ渡す Enumerator の `map` の一般の仕様（回しているあいだだけ番地 `T` を書き換える `%each_pack`）**:
`enumr_map_stopsE_twoTX` の、値を分けずにそのままブロックに渡す Enumerator（`ValsOther`。Hash の `each_slice(n)`・`each_cons(n)` の
Enumerator など）の形。`%each_pack` は回しているあいだだけ `h` の中の番地 `T` を書き換えてよく（`ChunkStopsETX`）、`J` は `T` の
書き換えで、`Q` は長さを変えない `T` の書き換えで崩れないこと。ブロックは `break`（`d` は呼び出し元より外の深さ）か例外で抜けてもよく、
そのとき `map` も同じ `break`・例外で止まって `Q` を満たす。`%each_pack` が `break`・例外で抜けたあとも `T` を戻すなら（`B`・`X`）、
止まったときのヒープは `h` から `W0` と結果の配列だけを書き換えたもの（docs/decisions/2026-12-09-map-one-etx.md）。
`enumr_map_stopsE` は `T` が空で、利用者のブロックが `break` で抜けない場合。 -/
theorem enumr_map_stopsE_TX {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 T : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#map&") (hvo : ValsOther h a) (hW0 : ∀ j, W0 j → j < h.length) (hT : ∀ j, T j → j < h.length)
    (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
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
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (vs ++ [v']) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ vs, r = .ok (.ref "Array" h.length) ∧ s'.env = st.env ∧ vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
          HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∨
        (∃ cl m rv, r = .error (.exc cl m rv) ∧ Q (.exc cl m rv) s' ∧
          (X → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap)) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧
          (B → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap))) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t } :=
    fun i vs s t hJ => hJT i vs s _ hJ (HeapUpd.append _ _ _)
  have hv := hvo.denote_eq
  rw [← hst] at hv
  have hv' : ∀ call body c' fr out, denote call (enumrValsE body) c'
      ⟨[("%block", .bool true), ("self", .ref "Enumerator" a)], out, st.heap, fr⟩ =
      denote call body c' ⟨[("%block", .bool true), ("self", .ref "Enumerator" a)], out, st.heap, fr⟩ :=
    fun call body c' fr out => hv _ _ _ _ (by simp [curRef, ctorKey, selfKey, List.lookup]) rfl
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrMap]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [Methods.find?, withHomeO, enumrMapBody, hv', enumrMapBodyP, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO, enumPushE,
    Methods.find?, withHomeO,
    selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" q), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F vs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    vs.length = i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := F }
  let Q' : Error → St → Prop := fun e s => (∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∧
    ((∃ cl m rv, e = .exc cl m rv) ∨ ∃ d w, e = .brkOut d w ∧ d < st.frames.length)
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  let YB : Blk := yieldBlkO [enumX] [enumX, enumY, cmpVar] ((do
      let __do_lift ← var "%r"
      let __do_lift_1 ← denoteArgs (table ms (k + 4))
        [Expr.yield [Expr.var enumX]]
      dispatch (table ms (k + 4)) __do_lift "<<" __do_lift_1 : RubyM Value) { c with blk := some Y })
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
    have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" q := by
      rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
    rcases hY i hi vs _ v hJ1 hus' (arrGet_lt hva) hR with ⟨v', s2, hY2, he2, hu2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hB2, hQ⟩ |
      ⟨cl, m, rv, s2, hY2, hX2, hQ⟩
    · left
      have hq2 : arrGet s2.heap q = some vs := hu2.arrGet hq0 hva
      have hql : q < s2.heap.length := arrGet_lt hq2
      have hpush : arraySendO c.mode q "<<" [v'] s2 =
          (.ok (.ref "Array" q), { s2 with heap := s2.heap.set q (.arr (vs ++ [v'])) }) := by
        simp [arraySendO, hq2, St.setHeap]
      refine ⟨.ref "Array" q, St.mk s.env s2.out (s2.heap.set q (.arr (vs ++ [v'])))
        (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
      · dsimp only [YB]
        rw [yieldBlkO_cons hF]
        simp at he2
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
          yieldM, yieldO, hm1, hY2, dispatch_array, hpush, he2]
      · exact (hu2.mono (fun j hj => .inl hj)).trans (HeapUpd.set (W := WQ) (.inr rfl) _)
      · refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs ++ [v'], rfl, ?_, ?_, ?_, ?_, ?_,
          by simp [hvl], arrGet_set_self hql _, ?_⟩
        all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
        · simp [lookup_set_ne, hr]
        · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
        · simp
        · simp
        · simp
        · have := hJe _ _ _ s.env (hJq _ _ _ (.arr (vs ++ [v'])) hJ2)
          simpa using this
    · right; left
      refine ⟨d, w, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
        by simp [S0]; omega, fun hb => (hB2 hb).mono fun _ h => .inl h,
        fun E' => ⟨fun E'' => by simpa using hQ E'', .inr ⟨d, w, rfl, hd⟩⟩⟩
      dsimp only [YB]
      rw [yieldBlkO_cons hF]
      simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
        yieldM, yieldO, hm1, hY2]
    · right; right
      refine ⟨cl, m, rv, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
        fun hx => (hX2 hx).mono fun _ h => .inl h, fun E' => ⟨fun E'' => by simpa using hQ E'', .inl ⟨cl, m, rv, rfl⟩⟩⟩
      dsimp only [YB]
      rw [yieldBlkO_cons hF]
      simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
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



/-- **ブロックが例外で抜けてよい Enumerator の `map` の一般の仕様**: 番地 `a` の Enumerator の `%each_pack`（`pack`）が、
ブロックが番地 `W0` と結果の配列（番地 `h.length`）を書き換えてよく、`break` か例外で抜けてよい形で `n` 個の値を順に渡すとする
（`ChunkStopsE`。呼ぶときの状態の前提 `P` はヒープだけで決まる、`map` が結果の配列を作った直後に成り立つもの）。`i` 回目の
ブロックは、値を返して不変条件 `J i vs`（`vs` はそれまでに集めた値）を `J (i + 1) (vs ++ [v'])` に進めるか、例外で抜けて `Q` を
満たす（`Q` はローカル変数によらない）とする。このとき `map { ... }` は、ブロックがどれも値を返せば値を集めた新しい配列
（番地 `h.length`）を返し、例外で抜ければ同じ例外で止まって `Q` を満たす。`enumr_map_endWM` の正常に終わる形の、例外を許した形。 -/
theorem enumr_map_stopsE {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#map&") (hvo : ValsOther h a) (hW0 : ∀ j, W0 j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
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
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (vs ++ [v']) s') ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ vs, r = .ok (.ref "Array" h.length) ∧ s'.env = st.env ∧ vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
          HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∨
        (∃ cl m rv, r = .error (.exc cl m rv) ∧ Q (.exc cl m rv) s')) := by
  obtain ⟨r, s', hrun, hc⟩ := enumr_map_stopsE_TX (B := False) (X := False) (T := fun _ => False)
    (Q := fun e s => (∃ cl m rv, e = .exc cl m rv) ∧ Q e s) hms hvo hW0 (fun _ h => h.elim) hP
    (chunkStopsETX_of_B (chunkStopsETB_of_ET (chunkStopsET_of_E hpack))) Y st J hst hJe
    (fun i vs s H hJ hu => by obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu; exact hJh i vs s t hJ)
    (fun e s H hQ hu hl => by
      obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu
      obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      simpa using hQ) hJq hJ0
    (fun i hi vs s v hJ hu hl hR =>
      (hY i hi vs s v hJ (hu.mono fun _ h => h.elim .inl fun h => h.elim False.elim .inr) hl hR).imp id
        (fun ⟨cl, m, rv, s', h1, hQ⟩ => .inr ⟨cl, m, rv, s', h1, False.elim, fun E => ⟨⟨cl, m, rv, rfl⟩, hQ E⟩⟩))
  refine ⟨r, s', hrun, ?_⟩
  rcases hc with hc | ⟨cl, m, rv, h1, ⟨_, hQ⟩, _⟩ | ⟨d, w, _, _, ⟨⟨_, _, _, he⟩, _⟩, _⟩
  · exact .inl hc
  · exact .inr ⟨cl, m, rv, h1, hQ⟩
  · cases he

/-- **`enumr_map_stopsE` の、値を2つ渡す Enumerator の形**（docs/decisions/2026-12-08-enumerator-values.md）: `each_with_index`・
`with_index`・`each_with_object` を覚えた Enumerator（`ValsTwo`）の `map` は、`%each_pack` がまとめた2要素の配列 `[x, y]` を分けて
`yield(x, y)` でブロックに渡す。`%each_pack` が渡す値はどれも2要素の配列で（`hR2`）、ブロックは2要素の配列1つと、その要素2つを
同じに受ける（`hsplit`。引数が2つ以上の Ruby のブロックはそう。`yieldBlkO_split`）とする。ほかの前提と結論は `enumr_map_stopsE` と同じ。`%each_pack` は回しているあいだだけ `h` の中の番地 `T` を書き換えてよく
（`ChunkStopsET`。Hash の `each_with_object` の Enumerator）、`J` は `T` の書き換えで、`Q` は長さを変えない `T` の書き換えで崩れないこと。
ブロックは `break` で抜けてもよく（`d` は呼び出し元より外の深さ）、そのとき `map` も同じ `break` で止まって `Q` を満たす。`%each_pack` が
`break` で抜けたあとも `T` を戻すなら（`ChunkStopsETB` の `B`）、止まったときのヒープは `h` から `W0` と結果の配列だけを書き換えたもの
（docs/decisions/2026-12-09-map-select-break.md）。
例外についても同じ（`ChunkStopsETX` の `X`。docs/decisions/2026-12-09-tmp-write-exc-restore.md）。 -/
theorem enumr_map_stopsE_twoTX {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 T : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#map&") (hvt : ValsTwo h a) (hW0 : ∀ j, W0 j → j < h.length) (hT : ∀ j, T j → j < h.length)
    (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (hpack : ChunkStopsETX B X (fun j => W0 j ∨ j = h.length) T
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.arr []]) n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (Y : Blk) (hsplit : ∀ s p x0 x1, arrGet s.heap p = some [x0, x1] → Y [x0, x1] s = Y [.ref "Array" p] s)
    (st : St) (J : Nat → List Value → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJT : ∀ i vs s (H : Heap), J i vs s → HeapUpd T s.heap H → J i vs { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => W0 j ∨ T j ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (vs ++ [v']) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ vs, r = .ok (.ref "Array" h.length) ∧ s'.env = st.env ∧ vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
          HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∨
        (∃ cl m rv, r = .error (.exc cl m rv) ∧ Q (.exc cl m rv) s' ∧
          (X → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap)) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧
          (B → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap))) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t } :=
    fun i vs s t hJ => hJT i vs s _ hJ (HeapUpd.append _ _ _)
  have hpr : enumrMapBody.hasProcRet = false := by decide
  have hv := hvt.denote_eq
  rw [← hst] at hv
  have hv' : ∀ call body c' fr out, denote call (enumrValsE body) c'
      ⟨[("%block", .bool true), ("self", .ref "Enumerator" a)], out, st.heap, fr⟩ =
      denote call body.splitYield c' ⟨[("%block", .bool true), ("self", .ref "Enumerator" a)], out, st.heap, fr⟩ :=
    fun call body c' fr out => hv _ _ _ _ (by simp [curRef, ctorKey, selfKey, List.lookup]) rfl
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrMap]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [Methods.find?, withHomeO, enumrMapBody, hv', enumrMapBodyP, Expr.splitYield, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO, enumPushE,
    Methods.find?, withHomeO,
    selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" q), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F vs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    vs.length = i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := F }
  let Q' : Error → St → Prop := fun e s => (∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∧
    ((∃ cl m rv, e = .exc cl m rv) ∨ ∃ d w, e = .brkOut d w ∧ d < st.frames.length)
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  let YB : Blk := yieldBlkO [enumX] [enumX, enumY, cmpVar] ((do
      let __do_lift ← var "%r"
      let __do_lift_1 ← denoteArgs (table ms (k + 4))
        [Expr.yield [Expr.send (Expr.var enumX) "[]" [Expr.int 0], Expr.send (Expr.var enumX) "[]" [Expr.int 1]]]
      dispatch (table ms (k + 4)) __do_lift "<<" __do_lift_1 : RubyM Value) { c with blk := some Y })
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
  have hstep : ∀ i (_ : i < n) s v, J' i s → HeapUpd (fun j => WQ j ∨ T j) (st.heap ++ [HeapObj.arr []]) s.heap →
      R i s.heap v →
      (∃ v' s', YB [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd WQ s.heap s'.heap ∧ J' (i + 1) s') ∨
      (∃ d w s', YB [v] s = (.error (.brkOut d w), s') ∧ d < S0.frames.length ∧ (B → HeapUpd WQ s.heap s'.heap) ∧
        ∀ E : Env, Q' (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', YB [v] s = (.error (.exc cl m rv), s') ∧ (X → HeapUpd WQ s.heap s'.heap) ∧
        ∀ E : Env, Q' (.exc cl m rv) { s' with env := E }) := by
    intro i hi s v ⟨E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJs⟩ hus hR
    obtain ⟨p, x0, x1, hvp, hp⟩ := hR2 _ _ _ hR
    have hus' : HeapUpd (fun j => W0 j ∨ T j ∨ st.heap.length ≤ j) st.heap s.heap :=
      HeapUpd.mono (fun j (hj : WQ j ∨ T j) => hj.elim (fun hj => hj.elim .inl (fun hj => .inr (.inr (Nat.le_of_eq hj.symm))))
        (fun hj => .inr (.inl hj))) ((HeapUpd.append _ _ _).trans hus)
    have hJ1 : J i vs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs
    have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
      rw [lookup_set_ne _ _ (by decide)]; exact hm
    have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" q := by
      rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
    rcases hY i hi vs _ v hJ1 hus' (arrGet_lt hva) hR with ⟨v', s2, hY2, he2, hu2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hB2, hQ⟩ |
      ⟨cl, m, rv, s2, hY2, hX2, hQ⟩
    · left
      have hq2 : arrGet s2.heap q = some vs := hu2.arrGet hq0 hva
      have hql : q < s2.heap.length := arrGet_lt hq2
      have hpush : arraySendO c.mode q "<<" [v'] s2 =
          (.ok (.ref "Array" q), { s2 with heap := s2.heap.set q (.arr (vs ++ [v'])) }) := by
        simp [arraySendO, hq2, St.setHeap]
      refine ⟨.ref "Array" q, St.mk s.env s2.out (s2.heap.set q (.arr (vs ++ [v'])))
        (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
      · dsimp only [YB]
        rw [yieldBlkO_cons hF]
        simp at he2
        simp only [hvp] at hY2 hr1 hm1 ⊢
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
          arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1), hp, yieldM, yieldO, hm1, (fun s => hsplit s p x0 x1), hY2, dispatch_array, hpush, he2]
        all_goals simp [hvp]
      · exact (hu2.mono (fun j hj => .inl hj)).trans (HeapUpd.set (W := WQ) (.inr rfl) _)
      · refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs ++ [v'], rfl, ?_, ?_, ?_, ?_, ?_,
          by simp [hvl], arrGet_set_self hql _, ?_⟩
        all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
        · simp [lookup_set_ne, hr]
        · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
        · simp
        · simp
        · simp
        · have := hJe _ _ _ s.env (hJq _ _ _ (.arr (vs ++ [v'])) hJ2)
          simpa using this
    · right; left
      refine ⟨d, w, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
        by simp [S0]; omega, fun hb => (hB2 hb).mono fun _ h => .inl h,
        fun E' => ⟨fun E'' => by simpa using hQ E'', .inr ⟨d, w, rfl, hd⟩⟩⟩
      dsimp only [YB]
      rw [yieldBlkO_cons hF]
      simp only [hvp] at hY2 hr1 hm1 ⊢
      simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
        arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1), hp, yieldM, yieldO, hm1, (fun s => hsplit s p x0 x1), hY2, dispatch_array]
      all_goals simp [hvp]
    · right; right
      refine ⟨cl, m, rv, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
        fun hx => (hX2 hx).mono fun _ h => .inl h, fun E' => ⟨fun E'' => by simpa using hQ E'', .inl ⟨cl, m, rv, rfl⟩⟩⟩
      dsimp only [YB]
      rw [yieldBlkO_cons hF]
      simp only [hvp] at hY2 hr1 hm1 ⊢
      simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
        arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1), hp, yieldM, yieldO, hm1, (fun s => hsplit s p x0 x1), hY2, dispatch_array]
      all_goals simp [hvp]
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



/-- **`enumr_map_stopsE_twoTX` の `X` が偽の場合**（`break` のあとだけ `T` が戻る形。`chunkStopsETX_of_B`）。 -/
theorem enumr_map_stopsE_twoTB {B : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 T : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#map&") (hvt : ValsTwo h a) (hW0 : ∀ j, W0 j → j < h.length) (hT : ∀ j, T j → j < h.length)
    (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (hpack : ChunkStopsETB B (fun j => W0 j ∨ j = h.length) T
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.arr []]) n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (Y : Blk) (hsplit : ∀ s p x0 x1, arrGet s.heap p = some [x0, x1] → Y [x0, x1] s = Y [.ref "Array" p] s)
    (st : St) (J : Nat → List Value → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJT : ∀ i vs s (H : Heap), J i vs s → HeapUpd T s.heap H → J i vs { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => W0 j ∨ T j ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (vs ++ [v']) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ vs, r = .ok (.ref "Array" h.length) ∧ s'.env = st.env ∧ vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
          HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∨
        (∃ cl m rv, r = .error (.exc cl m rv) ∧ Q (.exc cl m rv) s') ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧
          (B → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap))) := by
  obtain ⟨r, s', hrun, hc⟩ := enumr_map_stopsE_twoTX (X := False) hms hvt hW0 hT hP (chunkStopsETX_of_B hpack) hR2 Y hsplit st J Q hst hJe hJT hQT hJq hJ0
    (fun i hi vs s v hJ hu hl hR => (hY i hi vs s v hJ hu hl hR).imp id (Or.imp id
      (fun ⟨cl, m, rv, s', h1, hQ⟩ => ⟨cl, m, rv, s', h1, False.elim, hQ⟩)))
  exact ⟨r, s', hrun, hc.imp id (Or.imp (fun ⟨cl, m, rv, h1, hQ, _⟩ => ⟨cl, m, rv, h1, hQ⟩) id)⟩

/-- **`enumr_map_stopsE` の、値を2つ渡す Enumerator の形**: `enumr_map_stopsE_twoTB` の `B` が偽で、ブロックが `break` で抜けない形。
`%each_pack` は回しているあいだだけ `h` の中の番地 `T` を書き換えてよい（`ChunkStopsET`。Hash の `each_with_object` の Enumerator）。 -/
theorem enumr_map_stopsE_twoT {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 T : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#map&") (hvt : ValsTwo h a) (hW0 : ∀ j, W0 j → j < h.length) (hT : ∀ j, T j → j < h.length)
    (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (hpack : ChunkStopsET (fun j => W0 j ∨ j = h.length) T
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.arr []]) n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (Y : Blk) (hsplit : ∀ s p x0 x1, arrGet s.heap p = some [x0, x1] → Y [x0, x1] s = Y [.ref "Array" p] s)
    (st : St) (J : Nat → List Value → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJT : ∀ i vs s (H : Heap), J i vs s → HeapUpd T s.heap H → J i vs { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => W0 j ∨ T j ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (vs ++ [v']) s') ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ vs, r = .ok (.ref "Array" h.length) ∧ s'.env = st.env ∧ vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
          HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∨
        (∃ cl m rv, r = .error (.exc cl m rv) ∧ Q (.exc cl m rv) s')) := by
  obtain ⟨r, s', hrun, hc⟩ := enumr_map_stopsE_twoTB (B := False)
    (Q := fun e s => (∃ cl m rv, e = .exc cl m rv) ∧ Q e s) hms hvt hW0 hT hP (chunkStopsETB_of_ET hpack) hR2 Y hsplit st J
    hst hJe hJT (fun e s H hQ hu hl => ⟨hQ.1, hQT e s H hQ.2 hu hl⟩) hJq hJ0
    (fun i hi vs s v hJ hu hl hR => (hY i hi vs s v hJ hu hl hR).imp id
      (fun ⟨cl, m, rv, s', h1, hQ⟩ => .inr ⟨cl, m, rv, s', h1, fun E => ⟨⟨cl, m, rv, rfl⟩, hQ E⟩⟩))
  refine ⟨r, s', hrun, ?_⟩
  rcases hc with hc | ⟨cl, m, rv, h1, _, hQ⟩ | ⟨d, w, _, _, ⟨⟨_, _, _, he⟩, _⟩, _⟩
  · exact .inl hc
  · exact .inr ⟨cl, m, rv, h1, hQ⟩
  · cases he

/-- **`enumr_map_stopsE` の、値を2つ渡す Enumerator の形（回しているあいだに書き換える番地がない形）**: `enumr_map_stopsE_twoT` の
`T` が空の場合（`chunkStopsET_of_E`）。 -/
theorem enumr_map_stopsE_two {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#map&") (hvt : ValsTwo h a) (hW0 : ∀ j, W0 j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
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
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (vs ++ [v']) s') ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ vs, r = .ok (.ref "Array" h.length) ∧ s'.env = st.env ∧ vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
          HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∨
        (∃ cl m rv, r = .error (.exc cl m rv) ∧ Q (.exc cl m rv) s')) :=
  enumr_map_stopsE_twoT (T := fun _ => False) hms hvt hW0 (fun _ h => h.elim) hP (chunkStopsET_of_E hpack) hR2 Y hsplit st J Q hst hJe
    (fun i vs s H hJ hu => by obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu; exact hJh i vs s t hJ)
    (fun e s H hQ hu hl => by
      obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu
      obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      simpa using hQ) hJq hJ0
    (fun i hi vs s v hJ hu => hY i hi vs s v hJ (hu.mono fun _ h => h.elim .inl fun h => h.elim False.elim .inr))

end SpinelSem
