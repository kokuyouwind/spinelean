import SpinelSem.ChunkEachLemmas
import SpinelSem.ChunkRunLemmas
import SpinelSem.EnumrValsLemmas

/-!
# ブロックを覚える `chunk` の Enumerator の `map`

docs/decisions/2026-12-03-chunk-map.md。`xs.chunk { |x| key }.map { |k, v| ... }` は、Enumerator の `map`（Enumerable の本体の
`each` を `%each_pack` にしたもの）が、呼び出しの前に作った結果の配列 `%r` に、ブロックの値を `<<` で足していく。
`<<` はヒープの決まった番地を書き換えるので、`ChunkYields`（ブロックはヒープを末尾に伸ばすだけ）では扱えない。
そこで、書き換えてよい番地 `W` を引数にした `ChunkYieldsW`（`YieldProtocol.lean`）を使う。`chunk` の Enumerator の `%each_pack` が
`ChunkYieldsW` を満たすこと（`enumr_chunk_pack_yieldsW`）は `ChunkEachLemmas.lean` にある。

- `enumr_map_yieldsW`: **Enumerator の `map` の一般の仕様**。`%each_pack` が値を順に渡すなら、`map` は新しい配列を作り、
  ブロックの値を順に集めたものを返す（ブロックはヒープの末尾に足すだけ。不変条件は集めた値の列も受け取る）
- `enumr_chunk_map`: それを `chunk` の Enumerator の `%each_pack` に当てはめたもの

渡す区切りの中身の性質（`chunkRuns_flatten`・`chunkRuns_keys_adj` など）は `ChunkRunLemmas.lean` にある。
-/

namespace SpinelSem


/-- Enumerator の `map` の、値を1つ渡す Enumerator のときの本体（Enumerable の `map` の `each` を `%each_pack` にしたもの。
ブロックなしなら Enumerator）。 -/
def enumrMapBodyP : Expr :=
  .ite .blockGiven (.seq (.assign enumR (.arr []))
    (.seq (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar] (enumPushE enumR (.yield [.var enumX]))) (.var enumR)))
    (enumrNewE "map" .nil)

/-- Enumerator の `map` の本体（覚えたメソッドの名前で分ける。docs/decisions/2026-12-08-enumerator-values.md）。 -/
def enumrMapBody : Expr := enumrValsE enumrMapBodyP

theorem builtinEnumTarget_enumrMap :
    builtinEnumTarget? "Enumerator#map&" = some (enumMethod "Enumerator" "map" [] [] enumrMapBody, true) := by
  with_unfolding_all rfl

/-- **Enumerator の `map` の一般の仕様（ブロックが決まった番地を書き換えてよい形）**: `enumr_map_endW` の、ブロックが
番地 `W0`（呼び出しの前からある番地）を書き換えてよい形。たとえば同じ Enumerator の `next` を呼ぶブロックは Enumerator の
位置を書き換える。`%each_pack` はブロックの書き換えてよい番地 `W0` と結果の配列（番地 `h.length`）を書き換えてよい形で、
呼ぶときの状態の前提 `P` のもとで値を渡すとする（`P` はヒープだけで決まる、`map` が結果の配列を作った直後に成り立つもの）。
`enumr_map_endW`（`W0` が空で `P` が自明な形）はその系。 -/
theorem enumr_map_endWM {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {pack : Blk → St → Outcome Value} {W0 : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#map&") (hvo : ValsOther h a)
    (hpk : pack = fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
    (hW0 : ∀ j, W0 j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (vs ++ [v']) s') :
    (ChunkYieldsW (fun j => W0 j ∨ j = h.length) pack P (h ++ [.arr []]) n R →
      ∃ vs s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok (.ref "Array" h.length), s') ∧
        s'.env = st.env ∧ vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
        HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∧
    (∀ (cl m : String) (rv : Value), ChunkErrW (fun j => W0 j ∨ j = h.length) pack P (h ++ [.arr []]) n R (.exc cl m rv) →
      ∃ s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.error (.exc cl m rv), s') ∧
        HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧
        ∃ (vs : List Value) (e : Env) (F : List Env), J n vs { s' with env := e, frames := F }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrMapBody.hasProcRet = false := by decide
  have hv := hvo.denote_eq
  rw [← hst] at hv
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrMap]
  have hv' : ∀ call body c' fr out, denote call (enumrValsE body) c'
      ⟨[("%block", .bool true), ("self", .ref "Enumerator" a)], out, st.heap, fr⟩ =
      denote call body c' ⟨[("%block", .bool true), ("self", .ref "Enumerator" a)], out, st.heap, fr⟩ :=
    fun call body c' fr out => hv _ _ _ _ (by simp [curRef, ctorKey, selfKey, List.lookup]) rfl
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [hpr, Methods.find?, withHomeO, enumrMapBody, hv', enumrMapBodyP,  enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO, enumPushE,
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
    vs.length = i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := F }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  let YB : Blk := yieldBlkO [enumX] [enumX, enumY, cmpVar] ((do
      let __do_lift ← var "%r"
      let __do_lift_1 ← denoteArgs (table ms (k + 4)) [Expr.yield [Expr.var enumX]]
      dispatch (table ms (k + 4)) __do_lift "<<" __do_lift_1 : RubyM Value) { c with blk := some Y })
  let S0 : St := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)
  have hJ'e : ∀ i s (e : Env), J' i s → J' i { s with env := e } :=
    fun i s e ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ => ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJe _ _ _ e hJ⟩
  have hJ'h : ∀ i s (t : Heap), J' i s → J' i { s with heap := s.heap ++ t } :=
    fun i s t ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ =>
      ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, arrGet_append_list h7 t, hJh _ _ _ t hJ⟩
  let WQ : Nat → Prop := fun j => W0 j ∨ j = st.heap.length
  have hq0 : ¬ W0 q := fun h => Nat.lt_irrefl _ (hW0 _ h)
  have hstep : ∀ i (_ : i < n) s v, J' i s → HeapUpd WQ (st.heap ++ [HeapObj.arr []]) s.heap → R i s.heap v →
      ∃ v' s', YB [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd WQ s.heap s'.heap ∧ J' (i + 1) s' := by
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
  subst hpk
  refine ⟨fun hpack => ?_, fun cl m rv hpack => ?_⟩
  · obtain ⟨r, s', hrun, he', hu, E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ :=
      hpack YB S0 J' (hP _ rfl) (HeapUpd.refl _ _) hJ'e hJ'h hJ'0 hstep
    have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [hr]
    refine ⟨vs, _, rfl, rfl, hvl, hva, ?_, ?_⟩
    · exact HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hu)
    · have := hJe _ _ _ st.env hJn
      simpa using this
  · obtain ⟨s', hrun, hu, e, F', E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ :=
      hpack YB S0 J' (hP _ rfl) (HeapUpd.refl _ _) hJ'e hJ'h hJ'0 hstep
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
    erw [hcb]
    simp only [excFix_exc]
    refine ⟨_, rfl, ?_, vs, e, F, by simpa [popFrameSt] using hJn⟩
    exact HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hu)

/-- **Enumerator の `map` の一般の仕様（2つの終わり方をまとめた形）**: 番地 `a` の Enumerator の `%each_pack`（`pack`）が、`map` の作る
結果の配列（番地 `h.length`）を書き換えてよい形で `n` 個の値を順に渡すとする。ブロックはヒープの末尾に足すだけで、不変条件 `J i vs`
（`vs` はそれまでに集めた値）を `J (i + 1) (vs ++ [v'])` に進めるものとする。このとき

- `%each_pack` が正常に終わるなら（`ChunkYieldsW`）、`map { ... }` は新しい配列を作り、ブロックの値を順に集めて返す
- `%each_pack` が `n` 個を渡したあと例外で止まるなら（`ChunkErrW`）、`map` も同じ例外で止まる

メソッドを開くところとブロック1回ぶんの議論は2つの場合で同じなので、1つの証明にまとめている。使うときは、下の
`enumr_map_yieldsW` と `enumr_map_errW`（`ChunkReservedLemmas.lean`）を使う。ブロックが決まった番地を書き換えてよい形
`enumr_map_endWM`の系。 -/
theorem enumr_map_endW {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {pack : Blk → St → Outcome Value}
    (hms : NoDef ms "Enumerator#map&") (hvo : ValsOther h a)
    (hpk : pack = fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    (ChunkYieldsW (· = h.length) pack (fun _ => True) (h ++ [.arr []]) n R →
      ∃ vs s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok (.ref "Array" h.length), s') ∧
        s'.env = st.env ∧ vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J n vs s') ∧
    (∀ (cl m : String) (rv : Value), ChunkErrW (· = h.length) pack (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv) →
      ∃ s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.error (.exc cl m rv), s') ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
        ∃ (vs : List Value) (e : Env) (F : List Env), J n vs { s' with env := e, frames := F }) := by
  have hW : (fun j => False ∨ j = h.length) = (· = h.length) := by funext j; simp
  have hY' : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => False ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd (fun _ => False) s.heap s'.heap ∧ J (i + 1) (vs ++ [v']) s' := by
    intro i hi vs s v hJ hu hl hR
    obtain ⟨v', s', h1, h2, ht, h4⟩ := hY i hi vs s v hJ (hu.mono (fun j hj => by simpa using hj)) hl hR
    exact ⟨v', s', h1, h2, heapUpd_false_iff.2 ht, h4⟩
  have hgen := enumr_map_endWM (W0 := fun _ => False) (P := fun _ => True) hms hvo hpk (fun _ h => h.elim) (fun _ _ => trivial)
    Y st J hst hJe hJh hJq hJ0 hY'
  rw [hW] at hgen
  have hm : ∀ H, HeapUpd (fun j => False ∨ h.length ≤ j) h H → HeapUpd (fun j => h.length ≤ j) h H :=
    fun H hu => hu.mono (fun j hj => by simpa using hj)
  refine ⟨fun hpack => ?_, fun cl m rv hpack => ?_⟩
  · obtain ⟨vs, s', h1, h2, h3, h4, h5, h6⟩ := hgen.1 hpack
    exact ⟨vs, s', h1, h2, h3, h4, hm _ h5, h6⟩
  · obtain ⟨s', h1, h2, h3⟩ := hgen.2 cl m rv hpack
    exact ⟨s', h1, hm _ h2, h3⟩

/-- **Enumerator の `map` の一般の仕様**: 番地 `a` の Enumerator の `%each_pack` が、`map` の作る結果の配列（番地 `h.length`）を
書き換えてよい形で `n` 個の値を順に渡すなら（`ChunkYieldsW`）、`map { ... }` は新しい配列を作り、ブロックの値を順に集めて返す。
ブロックはヒープの末尾に足すだけで、不変条件 `J i vs`（`vs` はそれまでに集めた値）を `J (i + 1) (vs ++ [v'])` に進めるものとする。
`J` は環境・ヒープの末尾への追加・結果の配列の書き換えで変わらないものとする。 -/
theorem enumr_map_yieldsW {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#map&") (hvo : ValsOther h a)
    (hpack : ChunkYieldsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J n vs s' :=
  (enumr_map_endW hms hvo rfl Y st J hst hJe hJh hJq hJ0 hY).1 hpack

/-- **`chunk` の Enumerator の `map`**: `xs.chunk { |x| key }.map { |k, v| ... }` は、区切り `[キー, 要素の配列]` を順にブロックに渡し、
ブロックの値を集めた新しい配列を返す。キーの Proc は状態を変えず、ブロックはヒープの末尾に足すだけのもの。 -/
theorem enumr_chunk_map {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms : NoDef ms "Enumerator#map&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (chunkRuns (ks.zip ys)).length) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runR (chunkRuns (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length = (chunkRuns (ks.zip ys)).length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J (chunkRuns (ks.zip ys)).length vs s' := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have hpack := enumr_chunk_pack_yieldsW (W := (· = h.length)) (k := k) (c := c) hms0 hms1 hms2
    (by omega) (by omega) (by omega) (fieldsGet_append_list hf _) hrecv hmeth (arrGet_append_list hw _)
    (arrGet_append_list ha _) hlen hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (heapUpd_alloc_mono hu)) hplain
  exact enumr_map_yieldsW hms (ValsOther.of_meth hf hmeth) hpack Y st J hst hJe hJh hJq hJ0 hY

end SpinelSem
