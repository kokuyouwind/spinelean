import SpinelSem.EnumrCallLemmas
import SpinelSem.PartitionLemmas
import SpinelSem.TmpWriteReadProtocol

/-!
# `with_index` の Enumerator を、同じ Enumerator の `next` を呼ぶブロックで回す

docs/decisions/2026-12-06-wi-self-next.md。

- `WiRecv`: 番地 `a` の Enumerator が、番地 `b` の Enumerator の `with_index(off)` を覚えている（位置などは問わない）
- `wi_chunkStopsETXSG`: 中の Enumerator の `%each_pack` が `ChunkStopsETXSG`（ブロックが受け手の Hash の値を書き換えてよく、読む組を
  呼ぶ側の不変条件が決める）を満たすときの形（docs/decisions/2026-12-11-hash-wi-rewrite.md）。`wi_chunkStopsET` はその系
- `wi_chunkStopsE`: **`with_index(off)` の Enumerator の `%each_pack`**（Enumerator 自身を書き換えてよく、例外で抜けてよい形）。
  元の Enumerator `b` の `%each_pack` が値 `R0 i` を順に渡す（`ChunkStopsE`）なら、`with_index(off)` の Enumerator の `%each_pack` は
  `i` 番目に組 `[x, off + i]`（新しい配列）を渡す（`wiR`）。覚えた受け手・メソッド・引数を読むのは呼んだときの1回だけなので、
  ブロックは Enumerator の番地 `a` を書き換えてよい（ブロックの中の `e.next` が位置を進める）。`wi_packSeqR` の、書き換えてよい
  番地と例外を許した形
- `arr_wi_chunkStopsE`: 元が配列の `each` の Enumerator の場合（`arr_enum_chunkStopsE` を重ねる）。`enumr_map_stopsE` などに渡すと
  `xs.each.with_index(off).map { |x, i| ... }` などの仕様が出る
-/

namespace SpinelSem

/-- 番地 `a` の Enumerator が、番地 `b` の Enumerator の `with_index(off)` を覚えている（位置・`peek` で覚えた値・終わった印は問わない）。 -/
def WiRecv (h : Heap) (a b : Nat) (off : Int) : Prop :=
  ∃ fs, fieldsGet h a = some fs ∧ Env.lookup fs enumrRecv = .ref "Enumerator" b ∧
    Env.lookup fs enumrMeth = .sym "with_index" ∧ Env.lookup fs enumrArg = .int off

theorem EnumSt.wiRecv {h : Heap} {a b i : Nat} {off : Int} {pk : Option Value}
    (hE : EnumSt h a (.ref "Enumerator" b) (.sym "with_index") (.int off) i pk) : WiRecv h a b off := by
  obtain ⟨fs, hf, hr, hm, ha, -⟩ := hE
  exact ⟨fs, hf, hr, hm, ha⟩

/-- **`with_index(off)` の Enumerator の `%each_pack`（読む組を呼ぶ側の不変条件が決める形）**: `wi_chunkStopsE` の、中の
Enumerator `b` の `%each_pack` の約束を `ChunkStopsETXSG`（docs/decisions/2026-12-11-hash-wi-rewrite.md。ブロックが受け手の Hash の値を
書き換えてよく、`break`・例外のあとも番地 `T` が戻り、読む組を呼ぶ側の不変条件が決める）で受け取る形。`with_index` は組の配列を
ヒープの末尾に足すだけなので、ヒープの関係 `SR`・`TR` が末尾への追加で成り立ち、`SR` が推移的なら、同じ約束になる。 -/
theorem wi_chunkStopsETXSG {B X : Prop} {W T : Nat → Prop} {SR TR : Heap → Heap → Prop} {G : Nat → Heap → Prop} {ms : Methods}
    {k a b n : Nat} {off : Int} {c : Ctx} {h : Heap} {Pb : Heap → Prop} {R0 : Nat → Heap → Value → Prop}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&")
    (hb : ChunkStopsETXSG B X W T SR TR G (fun y st => table ms (k + 2) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" b] { c with blk := some y } st) (fun st => Pb st.heap) h n R0)
    (hmono : RMono R0) (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (off + j))
    (hSRa : ∀ (H : Heap) o, SR H (H ++ [o])) (hSRt : ∀ H1 H2 H3, SR H1 H2 → SR H2 H3 → SR H1 H3)
    (hTRa : ∀ (H : Heap) o, TR H (H ++ [o])) :
    ChunkStopsETXSG B X W T SR TR G (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => WiRecv st.heap a b off ∧ Pb st.heap) h n (wiR R0 off h.length) := by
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
  have hcs : caseSelect c.mode (Value.sym "with_index") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 17 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 17 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[17]'_ = _ from enumrCallE_with_index]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg, denoteArgs_cons,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  generalize hY : yieldBlkO _ _ _ = Y
  obtain ⟨w1, w2, w3⟩ := hwi
  simp only [callBlockO]
  rw [show k + 3 = (k + 2) + 1 by omega, table_succ]
  simp only [blockName, methodKey] at w1 w2 w3 ⊢
  simp [invokeO, w1, w2, w3, procCallName]
  rw [builtinEnumTarget_withIndex]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  have hpr2 : (enumrWithIndexE ((Expr.var enumU).ite (Expr.int 0) (Expr.var cmpA))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [enumrWithIndexE, denote, rubym, selfKey, cmpA, enumU, blockGivenM, blockMarker, isAM]
  simp [enumI, Env.set, Env.lookup, List.lookup, List.filter, selfVal, evalSelf, liftE, denoteArgs_nil]
  simp [selfKey]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  generalize hY2 : yieldBlkO _ _ _ = Y2
  simp only [callBlockO]
  let W1 : Env := [("%i", Value.int off), ("%block", Value.bool true), ("self", Value.ref "Enumerator" b), ("%a", Value.int off)]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let S2 : St := { env := W1, out := st.out, heap := st.heap, frames := W1 :: P0 :: st.frames }
  let J' : Nat → St → Prop := fun i s => i ≤ n ∧ ∃ V P F, s.frames = V :: P :: F ∧
    List.lookup "%i" V = some (.int (off + i)) ∧ List.lookup "%block" V = some (.bool true) ∧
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
    intro i hi s v ⟨hin, V, P, F, hsf, hWi, hWb, hWx, hWy, hWc, hPb, hPx, hPy, hJF⟩ hus hR
    let arrO : HeapObj := .arr [v, .int (off + i)]
    let Ey : Env := (P.set enumX v).set enumY (.int (off + i))
    let Sy : St := { env := Ey, out := s.out, heap := s.heap ++ [arrO], frames := F }
    have hJy : J i Sy := by
      have := hJT i _ (s.heap ++ [arrO]) (hJ i _ Ey hJF) (HeapUpd.append _ _ _) (hTRa _ _)
      exact this
    have hRy : wiR R0 off h.length i Sy.heap (.ref "Array" s.heap.length) := by
      refine ⟨s.heap.length, v, rfl, hus.1, by simp [Sy, arrO], hmono _ _ _ _ hR⟩
    have hYv : ∀ r : Outcome Value, y [.ref "Array" s.heap.length] Sy = r →
        Y [v, .int (off + i)] { env := V.set enumX v, out := s.out, heap := s.heap, frames := P :: F } =
          excO (fun s1 => { s1 with env := V.set enumX v, frames := restoreVars P [enumX, enumY] s1.env :: s1.frames })
            (handleO (retToO (.retOut F.length) r)
              (fun u s1 => (.ok u, { s1 with env := V.set enumX v, frames := restoreVars P [enumX, enumY] s1.env :: s1.frames }))
              (fun u s1 => (.error (.brkOut F.length u), s1))) := by
      intro r hr
      subst hY hr
      rw [yieldBlkO_cons rfl]
      have hb1 : List.lookup blockMarker ((P.set enumX v).set enumY (Value.int (off + i))) = some (.bool true) := by
        simp [lookup_set_ite, blockMarker, enumX, enumY]; simpa [blockMarker] using hPb
      have hx1 : ((P.set enumX v).set enumY (Value.int (off + i))).lookup enumX = v := by
        rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self]
      simp [blockM, bindParams, yieldArgs, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, arrLit, allocO, yieldM, yieldO,
        hb1, hx1]
      rfl
    have hWb' : List.lookup blockMarker (V.set enumX v) = some (.bool true) := by
      simp [lookup_set_ite, blockMarker, enumX]; simpa [blockMarker] using hWb
    have hWi' : (V.set enumX v).lookup "%i" = .int (off + i) := by
      rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [env_lookup_eq, hWi]
    have hfi : Fits c.mode (off + i + 1) := by have := hfit (i + 1) (by omega); simpa [Int.add_assoc] using this
    have huy : HeapUpd (fun j => W j ∨ T j) h Sy.heap := hus.trans (HeapUpd.append _ _ _)
    rcases hy i hi Sy (.ref "Array" s.heap.length) hJy huy hRy with
      ⟨v', s', h1, he1, hu1, hsr1, hJ1⟩ | ⟨dd, w, s', h1, hdd, hB1, hQ⟩ | ⟨cl, m, rv, s', h1, hX1, hQ⟩
    · left
      have hYc := hYv _ h1
      simp only [retToO_ok, handleO_ok, excO_ok] at hYc
      subst hY2
      rw [yieldBlkO_cons hsf]
      simp [blockM, bindParams, yieldArgs_one, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, yieldM, yieldO, hWb', hWi', hYc,
        assign_run, binop, binopO]
      have hWi2 : ((V.set enumX v).set enumY v').lookup "%i" = .int (off + i) := by
        rw [Env.lookup_set_of_ne _ _ (by decide), hWi']
      simp [hWi2, evalBinOp_add hfi, liftE, Env.lookup_set_of_ne _ _ (show enumY ≠ "%i" by decide), Env.lookup_set_self]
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
  have hJ0 : J' 0 S2 := ⟨Nat.zero_le _, W1, P0, st.frames, rfl, by simp [W1], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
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

/-- **`with_index(off)` の Enumerator の `%each_pack`（中が回しているあいだだけ番地を書き換える形）**: `wi_chunkStopsE` の、中の
Enumerator `b` の `%each_pack` の約束を `ChunkStopsET`（回しているあいだだけ番地 `T` を書き換えて戻す）で受け取る形。`with_index` は
組の配列をヒープの末尾に足すだけなので、同じ `T` の約束になる。`T` が空の場合が `wi_chunkStopsE`。`wi_chunkStopsETXSG` の系。 -/
theorem wi_chunkStopsET {W T : Nat → Prop} {ms : Methods} {k a b n : Nat} {off : Int} {c : Ctx} {h : Heap}
    {Pb : Heap → Prop} {R0 : Nat → Heap → Value → Prop}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&")
    (hb : ChunkStopsET W T (fun y st => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } st) (fun st => Pb st.heap) h n R0)
    (hmono : RMono R0) (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (off + j)) :
    ChunkStopsET W T (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => WiRecv st.heap a b off ∧ Pb st.heap) h n (wiR R0 off h.length) :=
  chunkStopsET_of_B (chunkStopsETB_of_X (chunkStopsETX_of_ETXSG (wi_chunkStopsETXSG (G := fun _ _ => True) hms hwi
    (chunkStopsETXSG_of_ETX (chunkStopsETX_of_B (chunkStopsETB_of_ET hb))) hmono hfit (fun _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ => trivial))))

/-- **`with_index(off)` の Enumerator の `%each_pack`（Enumerator 自身を書き換えてよく、例外で抜けてよい形）**: 番地 `a` の
Enumerator が番地 `b` の Enumerator の `with_index(off)` を覚えていて（呼ぶときの状態の前提 `WiRecv`）、`b` の `%each_pack` が
値 `R0 i` を順にブロックに渡す（`ChunkStopsE`。`b` の前提 `Pb` はヒープだけで決まる）なら、`a` の `%each_pack` は `i` 番目に組
`[x, off + i]`（ヒープの末尾に置く新しい配列。`x` は `R0 i` を満たす）を渡す。ブロックは途中で `break` か例外で抜けてよい。
`R0` はヒープの末尾に足しても保たれ、添字 `off + j` が整数のモードに収まること。 -/
theorem wi_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a b n : Nat} {off : Int} {c : Ctx} {h : Heap}
    {Pb : Heap → Prop} {R0 : Nat → Heap → Value → Prop}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&")
    (hb : ChunkStopsE W (fun y st => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } st) (fun st => Pb st.heap) h n R0)
    (hmono : RMono R0) (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (off + j)) :
    ChunkStopsE W (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => WiRecv st.heap a b off ∧ Pb st.heap) h n (wiR R0 off h.length) :=
  chunkStopsE_of_ET (wi_chunkStopsET hms hwi (chunkStopsET_of_E hb) hmono hfit)

/-- **配列の `each` の Enumerator の `with_index(off)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が番地 `p` の配列
`xs` の `each` を覚えていれば、`with_index(off)` の Enumerator（番地 `a`）の `%each_pack` は `i` 番目に組 `[xs[i], off + i]` を渡す
（`wi_chunkStopsE` に `arr_enum_chunkStopsE` を重ねる）。ブロックは `a` を書き換えてよいが、`b` と配列 `p` は書き換えない。 -/
theorem arr_wi_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a b p : Nat} {off : Int} {xs : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hpW : ¬ W p)
    (hp : arrGet h p = some xs) (hfuel : xs.length < c.fuel) (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (off + j)) :
    ChunkStopsE W (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => WiRecv st.heap a b off ∧ ArrEnumRecv st.heap b p) h xs.length
      (wiR (seqR xs) off h.length) :=
  wi_chunkStopsE (Pb := fun H => ArrEnumRecv H b p) hms hwi
    (fun y st J Q hP hst hJe _ hJ0 hy => arr_enum_chunkStopsE (.inl rfl) (hms _ (by decide)) hpW hp hfuel y st J Q hP hst hJe hJ0
      (fun i hi s v hJs hu hR => (hy i hi s v hJs hu hR).imp id (Or.imp (fun ⟨d, w, s', h1, _, h3⟩ => ⟨d, w, s', h1, h3⟩) id)))
    (seqR_mono xs) hfit

end SpinelSem
