import SpinelSem.EnumrCallLemmas
import SpinelSem.SliceConsWiLemmas

/-!
# Enumerator に重ねた `each_with_object(memo)` の Enumerator の `%each_pack`

docs/decisions/2026-12-12-enumr-ewo-memo.md。`xs.each_slice(k).each_with_object(m)` のように、受け手が Enumerator の
`each_with_object(memo)`（ブロックなし）は、受け手の Enumerator と `each_with_object` と memo を覚えた Enumerator になる。その
`%each_pack` は、受け手の Enumerator の（Enumerable の本体の）`each_with_object(memo)` を、組の配列 `[x, memo]` を `yield` する
ブロックつきで呼び、それが受け手の `%each_pack` を回す。`with_index` の Enumerator（`wi_chunkStopsETXSG`）と同じ2段の形で、
添字の代わりにいつも同じ memo を渡す。

- `ewoRF`: `i` 番目に渡す値は、番地 `lo` 以上の新しい組の配列 `[x, memo]`（`x` は中の Enumerator の `i` 番目の値の関係 `R0 i` を満たす）
- `ewo_enumr_chunkStopsETXSG`・`ewo_enumr_chunkStopsE`: **中の Enumerator の `%each_pack` の約束から、`each_with_object(memo)` の
  Enumerator の `%each_pack` の約束を出す**
- `enumr_each_with_object_enumr`: `e.each_with_object(g)`（ブロックなし）は、`e` の `each_with_object(g)` を覚えた Enumerator を作る
- `arr_slice_ewo_chunkStopsE`・`arr_cons_ewo_chunkStopsE`・`range_slice_ewo_chunkStopsE`・`range_cons_ewo_chunkStopsE`: 中が配列・Range の
  `each_slice(n)`・`each_cons(n)` の Enumerator の場合
-/

namespace SpinelSem

/-- Enumerator の `each_with_object(memo)` の本体（Enumerable の本体の `each` を `%each_pack` に替えたもの）。ブロックがなければ
自分と `each_with_object` と memo を覚えた Enumerator を作る。 -/
def enumrEwoBody : Expr :=
  .ite .blockGiven
    (.seq (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar] (.yield [.var enumX, .var cmpA])) (.var cmpA))
    (.new "Enumerator" [.self, .sym "each_with_object", .var cmpA])

theorem builtinEnumTarget_enumrEwo :
    builtinEnumTarget? "Enumerator#each_with_object&" =
      some (enumMethod "Enumerator" "each_with_object" [cmpA] [] enumrEwoBody, true) := by
  kernel_rfl

theorem builtinEnumTarget_enumrEwoNB :
    builtinEnumTarget? "Enumerator#each_with_object" =
      some (enumMethod "Enumerator" "each_with_object" [cmpA] [] enumrEwoBody, false) := by
  kernel_rfl

/-- `each_with_object(g)` の Enumerator（中は Enumerator）の `%each_pack` が `i` 番目に渡す値: 番地 `lo` 以上の組の配列 `[x, g]`。
`x` は中の Enumerator が `i` 番目に渡す値（`R0 i`）。 -/
def ewoRF (R0 : Nat → Heap → Value → Prop) (g : Value) (lo : Nat) : Nat → Heap → Value → Prop :=
  fun i H v => ∃ p x, v = .ref "Array" p ∧ lo ≤ p ∧ arrGet H p = some [x, g] ∧ R0 i H x

/-- **Enumerator に重ねた `each_with_object(g)` の Enumerator の `%each_pack`（読む組を呼ぶ側の不変条件が決める形）**: 番地 `a` の
Enumerator が番地 `b` の Enumerator の `each_with_object(g)` を覚えていて、`b` の `%each_pack` が値 `R0 i` を順に渡す
（`ChunkStopsETXSG`）なら、`a` の `%each_pack` は `i` 番目に新しい組の配列 `[x, g]`（`x` は `R0 i` を満たす）を渡す。
`each_with_object` は組の配列をヒープの末尾に足すだけなので、ヒープの関係 `SR`・`TR` が末尾への追加で成り立ち `SR` が推移的なら、
同じ約束になる（`wi_chunkStopsETXSG` の写し）。memo `g` が番地なら、その中身はブロックが書き換えてよい（`W` に入れてよい）。 -/
theorem ewo_enumr_chunkStopsETXSG {B X : Prop} {W T : Nat → Prop} {SR TR : Heap → Heap → Prop} {G : Nat → Heap → Prop} {ms : Methods}
    {k a b n : Nat} {g : Value} {c : Ctx} {h : Heap} {Pb : Heap → Prop} {R0 : Nat → Heap → Value → Prop}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&")
    (hb : ChunkStopsETXSG B X W T SR TR G (fun y st => table ms (k + 2) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" b] { c with blk := some y } st) (fun st => Pb st.heap) h n R0)
    (hmono : RMono R0)
    (hSRa : ∀ (H : Heap) o, SR H (H ++ [o])) (hSRt : ∀ H1 H2 H3, SR H1 H2 → SR H2 H3 → SR H1 H3)
    (hTRa : ∀ (H : Heap) o, TR H (H ++ [o])) :
    ChunkStopsETXSG B X W T SR TR G (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => EnumObj st.heap a (.ref "Enumerator" b) (.sym "each_with_object") g ∧ Pb st.heap) h n (ewoRF R0 g h.length) := by
  intro y st J Q ⟨⟨fs, hf, hrecv, hmeth, harg⟩, hPb⟩ hst hsr hJ hJT hQT hG h0 hy
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%each_pack&" (by decide)
  show ∃ r s', table ms ((k + 3) + 1) _ _ _ st = (r, s') ∧ _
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
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs : caseSelect c.mode (Value.sym "each_with_object") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 12 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 12 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[12]'_ = enumrCallE true ("each_with_object", true, true) from rfl,
    denote_enumrCallE_each_with_object _ rfl hf hrecv (by decide)]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg, denoteArgs_cons,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  generalize hY : yieldBlkO _ _ _ = Y
  obtain ⟨w1, w2, w3⟩ := hwo
  simp only [callBlockO]
  rw [show k + 3 = (k + 2) + 1 by omega, table_succ]
  simp only [blockName, methodKey] at w1 w2 w3 ⊢
  simp [invokeO, w1, w2, w3, procCallName]
  rw [builtinEnumTarget_enumrEwo]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  have hpr2 : enumrEwoBody.hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [enumrEwoBody, denote, rubym, selfKey, cmpA, blockGivenM, blockMarker]
  simp [Env.lookup, List.lookup, selfVal, evalSelf, liftE, denoteArgs_nil]
  simp [selfKey]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  generalize hY2 : yieldBlkO _ _ _ = Y2
  simp only [callBlockO]
  let W1 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" b), ("%a", g)]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let S2 : St := { env := W1, out := st.out, heap := st.heap, frames := W1 :: P0 :: st.frames }
  let J' : Nat → St → Prop := fun i s => i ≤ n ∧ ∃ V P F, s.frames = V :: P :: F ∧
    List.lookup "%a" V = some g ∧ List.lookup "%block" V = some (.bool true) ∧
    List.lookup enumX V = none ∧ List.lookup enumY V = none ∧ List.lookup cmpVar V = none ∧
    List.lookup "%block" P = some (.bool true) ∧ List.lookup enumX P = none ∧ List.lookup enumY P = none ∧
    J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s => (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧
      ∀ E : Env, Q e { s with env := E, frames := s.frames.tail.tail }) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail.tail })
  have hstep : ∀ i (_ : i < n) s v, J' i s → HeapUpd (fun j => W j ∨ T j) h s.heap → R0 i s.heap v →
      (∃ v' s', Y2 [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ SR s.heap s'.heap ∧ J' (i + 1) s') ∨
      (∃ d w s', Y2 [v] s = (.error (.brkOut d w), s') ∧ d < S2.frames.length ∧
        (B → HeapUpd W s.heap s'.heap ∧ SR s.heap s'.heap) ∧ ∀ E : Env, Q' (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y2 [v] s = (.error (.exc cl m rv), s') ∧ (X → HeapUpd W s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q' (.exc cl m rv) { s' with env := E }) := by
    intro i hi s v ⟨hin, V, P, F, hsf, hWa, hWb, hWx, hWy, hWc, hPb, hPx, hPy, hJF⟩ hus hR
    let arrO : HeapObj := .arr [v, g]
    let Ey : Env := (P.set enumX v).set enumY g
    let Sy : St := { env := Ey, out := s.out, heap := s.heap ++ [arrO], frames := F }
    have hJy : J i Sy := by
      have := hJT i _ (s.heap ++ [arrO]) (hJ i _ Ey hJF) (HeapUpd.append _ _ _) (hTRa _ _)
      exact this
    have hRy : ewoRF R0 g h.length i Sy.heap (.ref "Array" s.heap.length) := by
      refine ⟨s.heap.length, v, rfl, hus.1, by simp [Sy, arrO], hmono _ _ _ _ hR⟩
    have hYv : ∀ r : Outcome Value, y [.ref "Array" s.heap.length] Sy = r →
        Y [v, g] { env := V.set enumX v, out := s.out, heap := s.heap, frames := P :: F } =
          excO (fun s1 => { s1 with env := V.set enumX v, frames := restoreVars P [enumX, enumY] s1.env :: s1.frames })
            (handleO (retToO (.retOut F.length) r)
              (fun u s1 => (.ok u, { s1 with env := V.set enumX v, frames := restoreVars P [enumX, enumY] s1.env :: s1.frames }))
              (fun u s1 => (.error (.brkOut F.length u), s1))) := by
      intro r hr
      subst hY hr
      rw [yieldBlkO_cons rfl]
      have hb1 : List.lookup blockMarker ((P.set enumX v).set enumY g) = some (.bool true) := by
        simp [lookup_set_ite, blockMarker, enumX, enumY]; simpa [blockMarker] using hPb
      have hx1 : ((P.set enumX v).set enumY g).lookup enumX = v := by
        rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self]
      simp [blockM, bindParams, yieldArgs, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, arrLit, allocO, yieldM, yieldO,
        hb1, hx1]
      rfl
    have hWb' : List.lookup blockMarker (V.set enumX v) = some (.bool true) := by
      simp [lookup_set_ite, blockMarker, enumX]; simpa [blockMarker] using hWb
    have hWi' : (V.set enumX v).lookup "%a" = g := by
      rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [env_lookup_eq, hWa]
    have huy : HeapUpd (fun j => W j ∨ T j) h Sy.heap := hus.trans (HeapUpd.append _ _ _)
    rcases hy i hi Sy (.ref "Array" s.heap.length) hJy huy hRy with
      ⟨v', s', h1, he1, hu1, hsr1, hJ1⟩ | ⟨dd, w, s', h1, hdd, hB1, hQ⟩ | ⟨cl, m, rv, s', h1, hX1, hQ⟩
    · left
      have hYc := hYv _ h1
      simp only [retToO_ok, handleO_ok, excO_ok] at hYc
      subst hY2
      rw [yieldBlkO_cons hsf]
      simp [blockM, bindParams, yieldArgs_one, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, yieldM, yieldO, hWb', hWi', hYc]
      have hJ1' : J (i + 1) { s' with env := s.env } := hJ _ _ _ hJ1
      refine ⟨_, _, ⟨rfl, rfl⟩, rfl, (HeapUpd.append _ _ _).trans hu1, hSRt _ _ _ (hSRa _ _) hsr1, by omega, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hJ1'⟩
      all_goals simp only [restoreVars, hWx, hWy, hWc, hPx, hPy, he1, Sy, Ey]
      all_goals simp only [lookup_filter_ite, lookup_set_ite]
      all_goals simp [enumX, enumY, cmpVar]
      all_goals first | omega | exact hWb | exact hPb
    · right; left
      have hYc := hYv _ h1
      simp only [retToO, handleO, excO, excFix] at hYc
      subst hY2
      rw [yieldBlkO_cons hsf]
      simp [blockM, bindParams, yieldArgs_one, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, yieldM, yieldO, hWb', hWi', hYc]
      refine ⟨_, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, by simp [S2]; omega,
        fun hb => ⟨(HeapUpd.append _ _ _).trans (hB1 hb).1, hSRt _ _ _ (hSRa _ _) (hB1 hb).2⟩, fun _ => .inl ⟨_, _, rfl, hdd, fun E' => by simpa using hQ E'⟩⟩
    · right; right
      have hYc := hYv _ h1
      simp only [retToO, handleO, excO, excFix] at hYc
      subst hY2
      rw [yieldBlkO_cons hsf]
      simp [blockM, bindParams, yieldArgs_one, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, yieldM, yieldO, hWb', hWi', hYc]
      refine ⟨_, _, _, _, ⟨⟨rfl, rfl, rfl⟩, rfl⟩,
        fun hx => ⟨(HeapUpd.append _ _ _).trans (hX1 hx).1, hSRt _ _ _ (hSRa _ _) (hX1 hx).2⟩, fun E => .inr ⟨_, _, _, rfl, fun E' => by simpa using hQ E'⟩⟩
  have hJ0 : J' 0 S2 := ⟨Nat.zero_le _, W1, P0, st.frames, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hJ 0 st W1 h0⟩
  have hJe : ∀ i s (e : Env), J' i s → J' i { s with env := e } := by
    intro i s e ⟨hin, V, P, F, hsf, r1, r2, r3, r4, r5, r6, r7, r8, hJF⟩
    exact ⟨hin, V, P, F, hsf, r1, r2, r3, r4, r5, r6, r7, r8, hJ _ _ e hJF⟩
  have hJT' : ∀ i s (H : Heap), J' i s → HeapUpd T s.heap H → TR s.heap H → J' i { s with heap := H } := by
    intro i s H ⟨hin, V, P, F, hsf, r1, r2, r3, r4, r5, r6, r7, r8, hJF⟩ hu ht
    exact ⟨hin, V, P, F, hsf, r1, r2, r3, r4, r5, r6, r7, r8, hJT _ _ H hJF hu ht⟩
  have hQT' : ∀ e s (H : Heap), Q' e s → HeapUpd T s.heap H → TR s.heap H → H.length = s.heap.length →
      Q' e { s with heap := H } := by
    intro e s H hq hu ht hl
    rcases hq with ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
    · exact .inl ⟨d, w, rfl, hd, fun E => hQT _ _ H (hQ E) hu ht hl⟩
    · exact .inr ⟨cl, m, rv, rfl, fun E => hQT _ _ H (hQ E) hu ht hl⟩
  have hG' : ∀ i s, J' i s → G i s.heap :=
    fun i s ⟨_, _, _, F, _, _, _, _, _, _, _, _, _, hJF⟩ => hG i { s with frames := F } hJF
  obtain ⟨r, sf, hcall, hcase⟩ := hb Y2 S2 J' Q' hPb hst hsr hJe hJT' hQT' hG' hJ0 hstep
  have hcall' : table ms (k + 2) (blockName (methodKey "Enumerator" "%each_pack")) [Value.ref "Enumerator" b]
      { mode := c.mode, fuel := c.fuel, blk := some Y2 }
      { env := W1, out := st.out, heap := st.heap, frames := W1 :: P0 :: st.frames } = (r, sf) := hcall
  rw [hcall']
  rcases hcase with ⟨v', rfl, hse, hu, hsr', hin, W, P, F, hsf, -, -, -, -, -, -, -, -, hJF⟩ |
      ⟨e, rfl, ⟨d', w, rfl, hdd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩, hBr, hXr⟩
  · simp [popFrameO, hsf]
    exact ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, hu, hsr', hJ _ _ _ hJF⟩⟩
  · have n1 : ¬ d' = st.frames.length + 1 := by omega
    have n2 : ¬ d' = st.frames.length := by omega
    simp [n1, n2]
    exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨_, rfl, hQ _, hBr, hXr⟩⟩
  · simp [popFrameSt]
    exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨_, rfl, by simpa using hQ _, hBr, hXr⟩⟩


theorem ewoRF_mono (R0 : Nat → Heap → Value → Prop) (g : Value) (lo : Nat) (hm : RMono R0) : RMono (ewoRF R0 g lo) :=
  fun _ _ t _ ⟨p, x, hv, hp, hg, hR⟩ => ⟨p, x, hv, hp, arrGet_append_list hg t, hm _ _ _ _ hR⟩

/-- **Enumerator に重ねた `each_with_object(g)` の Enumerator の `%each_pack`（例外で抜けてよい形）**: 番地 `a` の Enumerator が
番地 `b` の Enumerator の `each_with_object(g)` を覚えていて、`b` の `%each_pack` が値 `R0 i` を順に渡す（`ChunkStopsE`）なら、`a` の
`%each_pack` は `i` 番目に新しい組の配列 `[x, g]`（`x` は `R0 i` を満たす）を渡す。ブロックは `break` か例外で抜けてよい。
`ewo_enumr_chunkStopsETXSG` の系。 -/
theorem ewo_enumr_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a b n : Nat} {g : Value} {c : Ctx} {h : Heap}
    {Pb : Heap → Prop} {R0 : Nat → Heap → Value → Prop}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&")
    (hb : ChunkStopsE W (fun y st => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } st) (fun st => Pb st.heap) h n R0)
    (hmono : RMono R0) :
    ChunkStopsE W (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st)
      (fun st => EnumObj st.heap a (.ref "Enumerator" b) (.sym "each_with_object") g ∧ Pb st.heap) h n (ewoRF R0 g h.length) :=
  chunkStopsE_of_ET (chunkStopsET_of_B (chunkStopsETB_of_X (chunkStopsETX_of_ETXSG
    (ewo_enumr_chunkStopsETXSG (G := fun _ _ => True) hms hwo
      (chunkStopsETXSG_of_ETX (chunkStopsETX_of_B (chunkStopsETB_of_ET (chunkStopsET_of_E hb)))) hmono
      (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)))))

/-- **`e.each_with_object(g)`（ブロックなし。`e` は番地 `b` の Enumerator）は、ヒープの末尾に、`e` の `each_with_object(g)` を
覚えた Enumerator を作る。** -/
theorem enumr_each_with_object_enumr {ms : Methods} {k b : Nat} {g : Value} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hr : NoDef ms "Enumerator#each_with_object") :
    ∃ fs', dispatch (table ms (k + 2)) (.ref "Enumerator" b) "each_with_object" [g] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs'] }) ∧
      EnumSt (st.heap ++ [.fields fs']) st.heap.length (.ref "Enumerator" b) (.sym "each_with_object") g 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_enumrEwoNB, invokeBuiltinO, invokeDefO,
    enumMethod]
  have hpr : enumrEwoBody.hasProcRet = false := by
    decide
  simp only [hpr, withHomeO_false]
  simp [selfKey, rubym]
  simp [enumrEwoBody, denote, rubym, blockGivenM, blockMarker]
  simp [denoteArgs_nil, denoteArgs_cons, newObj, ctorName, methodKey]
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, var, Env.lookup, symLit]
  simp only [table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr3 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr3, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨_, fieldsGet_append_self _ _, ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, Value.truthy]

/-- **配列の `each_slice(n)` の Enumerator に重ねた `each_with_object(g)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が番地 `p`
の配列 `ys` の `each_slice(n)`（`0 < n`）を覚えていれば、番地 `a` の `each_with_object(g)` の Enumerator の `%each_pack` は `i` 番目に組
`[区切り, g]` を渡す。ブロックは `break` か例外で抜けてよい。 -/
theorem arr_slice_ewo_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a b p n : Nat} {g : Value} {fs : List (String × Value)}
    {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&") (hms0 : NoDef ms "Enumerator#%each_pack&")
    (hbW : ¬ W b) (hpW : ¬ W p)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" p)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (ha : arrGet h p = some ys) (hn : 0 < n) (hfuel : sliceLen ys.length n < c.fuel)
    (hkl : (n : Int) ≤ 9223372036854775807 := by omega) :
    ChunkStopsE W (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st)
      (fun st => EnumObj st.heap a (.ref "Enumerator" b) (.sym "each_with_object") g ∧ True) h (sliceLen ys.length n)
      (ewoRF (eachSliceRF ys n h.length) g h.length) :=
  ewo_enumr_chunkStopsE (Pb := fun _ => True) hms hwo
    (arr_slice_enumr_chunkStopsE hms0 hbW hpW hf hrecv hmeth harg ha hn hfuel hkl) (eachSliceRF_mono _ _ _)

/-- **配列の `each_cons(n)` の Enumerator に重ねた `each_with_object(g)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が番地 `p`
の配列 `ys` の `each_cons(n)`（`0 < n < 2^62`）を覚えていれば、番地 `a` の `each_with_object(g)` の Enumerator の `%each_pack` は `i` 番目に
組 `[窓, g]` を渡す。ブロックは `break` か例外で抜けてよい。 -/
theorem arr_cons_ewo_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a b p n : Nat} {g : Value} {fs : List (String × Value)}
    {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&") (hms0 : NoDef ms "Enumerator#%each_pack&")
    (hms1 : NoDef ms "Array#each_cons&") (hbW : ¬ W b) (hpW : ¬ W p) (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" p)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (ha : arrGet h p = some ys) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel) :
    ChunkStopsE W (fun y st => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st)
      (fun st => EnumObj st.heap a (.ref "Enumerator" b) (.sym "each_with_object") g ∧ True) h (ys.length + 1 - n)
      (ewoRF (eachConsRF ys n h.length) g h.length) :=
  ewo_enumr_chunkStopsE (Pb := fun _ => True) hms hwo
    (arr_cons_enumr_chunkStopsE hms0 hms1 hbW hpW hWt hf hrecv hmeth harg ha hn hn' hfuel) (eachConsRF_mono _ _ _)

/-- **Range の `each_slice(n)` の Enumerator に重ねた `each_with_object(g)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が
`lo..up`（`x` なら `lo...up`）の `each_slice(n)`（`0 < n < 2^62`）を覚えていれば、番地 `a` の `each_with_object(g)` の Enumerator の
`%each_pack` は `i` 番目に組 `[区切り, g]` を渡す。ブロックは `break` か例外で抜けてよい。 -/
theorem range_slice_ewo_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a b n : Nat} {g : Value} {lo up : Int} {x : Bool}
    {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&") (hms0 : NoDef ms "Enumerator#%each_pack&")
    (hms1 : NoDef ms "Range#each_slice&") (hbW : ¬ W b)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : rangeLen lo up x < c.fuel) :
    ChunkStopsE W (fun y st => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st)
      (fun st => EnumObj st.heap a (.ref "Enumerator" b) (.sym "each_with_object") g ∧ True) h
      (sliceLen (rangeLen lo up x) n) (ewoRF (eachSliceRF (rangeVals lo up x) n h.length) g h.length) :=
  ewo_enumr_chunkStopsE (Pb := fun _ => True) hms hwo
    (range_slice_enumr_chunkStopsE hms0 hms1 hbW hf hrecv hmeth harg hn hn' hfuel) (eachSliceRF_mono _ _ _)

/-- **Range の `each_cons(n)` の Enumerator に重ねた `each_with_object(g)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が
`lo..up`（`x` なら `lo...up`）の `each_cons(n)`（`0 < n < 2^62`）を覚えていれば、番地 `a` の `each_with_object(g)` の Enumerator の
`%each_pack` は `i` 番目に組 `[窓, g]` を渡す。ブロックは `break` か例外で抜けてよい。 -/
theorem range_cons_ewo_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a b n : Nat} {g : Value} {lo up : Int} {x : Bool}
    {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&") (hms0 : NoDef ms "Enumerator#%each_pack&")
    (hms1 : NoDef ms "Range#each_cons&") (hbW : ¬ W b) (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : rangeLen lo up x < c.fuel) :
    ChunkStopsE W (fun y st => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st)
      (fun st => EnumObj st.heap a (.ref "Enumerator" b) (.sym "each_with_object") g ∧ True) h
      (rangeLen lo up x + 1 - n) (ewoRF (eachConsRF (rangeVals lo up x) n h.length) g h.length) :=
  ewo_enumr_chunkStopsE (Pb := fun _ => True) hms hwo
    (range_cons_enumr_chunkStopsE hms0 hms1 hbW hWt hf hrecv hmeth harg hn hn' hfuel) (eachConsRF_mono _ _ _)

end SpinelSem
