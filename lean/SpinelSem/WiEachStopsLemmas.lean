import SpinelSem.EnumrCallLemmas
import SpinelSem.WiSelfLemmas
import SpinelSem.MapWithIndexLemmas
import SpinelSem.EnumrSliceNextLemmas

/-!
# `with_index(o)` と、その Enumerator の `each` の一般の仕様（途中で抜けてよい形）

docs/decisions/2026-12-07-wi-each-stops.md。これまでの `with_index` の Enumerator の `each`（`%with_index_each`）の仕様は、
`break` で抜ける形（`enumr_wi_each_untilW`）と値を集める形（`enumr_wi_each_mapsW`）だけだった。元の Enumerator を問わず、
正常に終わっても、`break` か例外で途中で抜けてもよい形にする。

- `wi_core_stopsE`: `with_index`・`each_with_index` の本体の繰り返し。元の Enumerator の `%each_pack` が `ChunkStopsE` で値を
  渡すなら、利用者のブロックは `i` 番目の値と添字 `o + i` を受け、成功して進むか、`break` か例外で抜けてよい
- `enumr_wi_each_stopsE`: **`with_index(o)` の Enumerator の `each` の一般の仕様**（`ChunkStopsE` と同じ形の結論）
- `enumr_with_index_stopsE`: ブロックつきの `with_index(o) { ... }` の同じ形
- `arr_wi_each_stopsE`・`range_wi_each_stopsE`: 元が配列・Range の `each` の Enumerator の当てはめ
- `wi_core_stopsW`・`enumr_wi_each_stopsW`・`times_wi_each_stopsW`: 元の Enumerator が `break` でだけ抜ける形（`ChunkStopsW`。
  `n.times` や、それを `reverse_each` で包んだもの）のとき
-/

namespace SpinelSem

/-- `wiBodyE` のブロックの1回ぶん（利用者のブロックが `break` する場合）。 -/
theorem wiBody_brk {ms : Methods} {k : Nat} {c : Ctx} {Y : Blk} {o : Int} {i : Nat} {E : Env} {F : List Env}
    {s s2 : St} {v w : Value} {d : Nat} (hF : s.frames = E :: F) (hE : WiFrame o i E)
    (hY2 : Y [v, .int (o + i)] { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } = (.error (.brkOut d w), s2)) :
    ∃ E', yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 4)) wiBodyE { c with blk := some Y }) [v] s =
      (.error (.brkOut d w), { s2 with env := s.env, frames := E' :: s2.frames }) := by
  obtain ⟨hI, hm, -, -, -⟩ := hE
  have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide)]; exact hm
  have hI1 : (E.set "%x" v).lookup "%i" = .int (o + i) := by
    rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hI)]
  rw [yieldBlkO_cons hF]
  simp [wiBodyE, bindParams, yieldArgs_one, enumX, enumY, enumI, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
    hI1, yieldM, yieldO, hm1, hY2]

/-- `wiBodyE` のブロックの1回ぶん（利用者のブロックが例外で抜ける場合）。 -/
theorem wiBody_exc {ms : Methods} {k : Nat} {c : Ctx} {Y : Blk} {o : Int} {i : Nat} {E : Env} {F : List Env}
    {s s2 : St} {v : Value} {cl m : String} {rv : Value} (hF : s.frames = E :: F) (hE : WiFrame o i E)
    (hY2 : Y [v, .int (o + i)] { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } = (.error (.exc cl m rv), s2)) :
    ∃ E', yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 4)) wiBodyE { c with blk := some Y }) [v] s =
      (.error (.exc cl m rv), { s2 with env := s.env, frames := E' :: s2.frames }) := by
  obtain ⟨hI, hm, -, -, -⟩ := hE
  have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide)]; exact hm
  have hI1 : (E.set "%x" v).lookup "%i" = .int (o + i) := by
    rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hI)]
  rw [yieldBlkO_cons hF]
  simp [wiBodyE, bindParams, yieldArgs_one, enumX, enumY, enumI, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
    hI1, yieldM, yieldO, hm1, hY2]

/-- **`with_index`・`each_with_index` の本体の繰り返し（例外で抜けてよい形）**: 添字 `%i` が `o` の環境 `E1` で、元の
Enumerator（番地 `b`）の `%each_pack` が値 `R0 i` を順に渡す（`ChunkStopsE`。前提 `Pb` はヒープだけで決まる）なら、`wiBodyE` の
ブロックは `i` 番目の値と添字 `o + i` を利用者のブロック `Y` に渡す。`Y` は成功して進むか、`break` か例外で抜けてよい。
`wi_core_untilW`・`wi_core_maps` の、元の Enumerator を問わず、正常に終わっても途中で抜けてもよい形。 -/
theorem wi_core_stopsE {W : Nat → Prop} {ms : Methods} {k b n : Nat} {c : Ctx} {h : Heap} {Pb : Heap → Prop}
    {R0 : Nat → Heap → Value → Prop} {o : Int}
    (hb : ChunkStopsE W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun s => Pb s.heap) h n R0)
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j))
    (Y : Blk) (st : St) (E1 : Env) (hE1 : WiFrame o 0 E1)
    (J : Nat → St → Prop) (Q : Error → St → Prop) (hPb : Pb st.heap) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R0 i s.heap v →
      (∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v, .int (o + i)] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', callBlockO (table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
        { c with blk := some (yieldBlkO [enumX] [enumX, enumY, cmpVar]
          (denote (table ms (k + 4)) wiBodyE { c with blk := some Y })) })
        (St.mk E1 st.out st.heap st.frames) = (r, s') ∧
      ((∃ v', r = .ok v' ∧ HeapUpd W h s'.heap ∧ J n s') ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s') ∨
        (∃ cl m rv, r = .error (.exc cl m rv) ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) := by
  generalize hYB : yieldBlkO _ _ _ = YB
  let J' : Nat → St → Prop := fun i s => ∃ E F, s.frames = E :: F ∧ WiFrame o i E ∧ J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s =>
    (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail })
  have hJ'0 : J' 0 (St.mk E1 st.out st.heap (E1 :: st.frames)) :=
    ⟨E1, st.frames, rfl, hE1, by simpa using hJe _ _ E1 hJ0⟩
  obtain ⟨r, s', hrun, hcase⟩ := hb YB (St.mk E1 st.out st.heap (E1 :: st.frames)) J' Q' hPb hst
    (fun i s e ⟨E, F, hF, h1, hJ⟩ => ⟨E, F, hF, h1, hJe _ _ e hJ⟩)
    (fun i s t ⟨E, F, hF, h1, hJ⟩ => ⟨E, F, hF, h1, hJh _ _ t hJ⟩)
    hJ'0 (by
      intro i hi s v ⟨E, F, hF, hE, hJs⟩ hus hR
      subst hYB
      rcases hY i hi { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } v (hJe _ _ _ hJs) hus hR with
        ⟨v', s2, hY2, he2, hu2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hQ⟩ | ⟨cl, m, rv, s2, hY2, hQ⟩
      · left
        have hfi : Fits c.mode (o + i + 1) := by
          have := hfit (i + 1) (by omega); simpa [Int.add_assoc] using this
        obtain ⟨E', hrun, hE'⟩ := wiBody_ok (ms := ms) (k := k) hfi hF hE hY2 (by simpa using he2)
        exact ⟨_, _, hrun, rfl, hu2, E', s2.frames, rfl, hE', by simpa using hJe _ _ s.env hJ2⟩
      · right; left
        obtain ⟨E', hrun⟩ := wiBody_brk (ms := ms) (k := k) (c := c) hF hE hY2
        exact ⟨d, w, _, hrun, by simp; omega, fun _ => .inl ⟨d, w, rfl, hd, fun E'' => by simpa using hQ E''⟩⟩
      · right; right
        obtain ⟨E', hrun⟩ := wiBody_exc (ms := ms) (k := k) (c := c) hF hE hY2
        exact ⟨cl, m, rv, _, hrun, fun E => .inr ⟨cl, m, rv, rfl, fun E'' => by simpa using hQ E''⟩⟩)
  rcases hcase with ⟨v', rfl, -, hu, E, F, hF, -, hJn⟩ | ⟨e, rfl, ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩⟩
  · exact ⟨_, _, callBlockO_ok (st := St.mk E1 st.out st.heap st.frames) hrun hF,
      .inl ⟨v', rfl, hu, by simpa using hJe _ _ E hJn⟩⟩
  · refine ⟨_, _, callBlockO_brkOut_ne (st := St.mk E1 st.out st.heap st.frames) hrun (by simp; omega),
      .inr (.inl ⟨d, w, rfl, hd, by simpa [popFrameSt] using hQ (s'.frames.headD E1)⟩)⟩
  · refine ⟨_, _, callBlockO_exc (st := St.mk E1 st.out st.heap st.frames) hrun, .inr (.inr ⟨cl, m, rv, rfl, fun E => ?_⟩)⟩
    simpa [popFrameSt] using hQ E

/-- 値を2つ受けてそのまま `yield` するブロックの1回ぶん（外のブロックが例外で抜ける場合）。 -/
theorem fwdBlk2_exc {call : Callee} {c0 : Ctx} {Y : Blk} {E0 : Env} {F : List Env} {s s2 : St} {v u : Value}
    {cl m : String} {rv : Value} (hm : List.lookup blockMarker E0 = some (.bool true)) (hF : s.frames = E0 :: F)
    (hY2 : Y [v, u] { env := (E0.set "%x" v).set "%y" u, out := s.out, heap := s.heap, frames := F } = (.error (.exc cl m rv), s2)) :
    ∃ E', yieldBlkO [enumX, enumY] [enumX, enumY] (denote call (.yield [.var enumX, .var enumY]) { c0 with blk := some Y }) [v, u] s =
      (.error (.exc cl m rv), { s2 with env := s.env, frames := E' :: s2.frames }) := by
  have hm1 : List.lookup blockMarker ((E0.set "%x" v).set "%y" u) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hm
  have hxv : List.lookup "%x" ((E0.set "%x" v).set "%y" u) = some v := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_self]
  rw [yieldBlkO_cons hF]
  simp [bindParams, yieldArgs, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, Env.lookup_set_self,
    Env.lookup_of_lookup hxv, yieldM, yieldO, hm1, hY2]

/-- **`with_index(o)` の Enumerator の `each` の一般の仕様（例外で抜けてよい形）**: 番地 `a` の Enumerator が番地 `b` の
Enumerator の `with_index(o)` を覚えていて（`WiRecv`。呼んだときに1回だけ読む）、`b` の `%each_pack` が値 `R0 i` を順に渡す
（`ChunkStopsE`）なら、`each { |v, i| ... }` は `i` 番目の値と添字 `o + i` をブロックに渡す。ブロックは成功して進むか、
`break` か例外で抜けてよい。`b` が覚えたメソッドは何でもよい（配列・Range・ArithmeticSequence・`reverse_each`・ほかの
`with_index` など）。`enumr_wi_each_untilW`（`break` で抜ける形）・`enumr_wi_each_mapsW`（値を集める形）の、正常に終わっても
途中で抜けてもよい形。 -/
theorem enumr_wi_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b n : Nat} {c : Ctx} {h : Heap} {Pb : Heap → Prop}
    {R0 : Nat → Heap → Value → Prop} {o : Int}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Enumerator#%with_index_each&")
    (hb : ChunkStopsE W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun s => Pb s.heap) h n R0)
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hP : WiRecv st.heap a b o) (hPb : Pb st.heap) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R0 i s.heap v →
      (∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v, .int (o + i)] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
  obtain ⟨fs, hf, hrecv, hmeth, harg⟩ := hP
  let E0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let st0 : St := ⟨E0, st.out, st.heap, E0 :: st.frames⟩
  let J0 : Nat → St → Prop := fun i s => ∃ E F, s.frames = E :: F ∧
    List.lookup blockMarker E = some (.bool true) ∧ List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧
    J i { s with frames := F }
  let Q0 : Error → St → Prop := fun e s =>
    (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail })
  have hJ00 : J0 0 st0 := ⟨E0, st.frames, rfl, rfl, rfl, rfl, by simpa using hJe _ _ E0 hJ0⟩
  obtain ⟨r, s', hrun, hcase⟩ := wi_core_stopsE hb hfit (wiFwdBlk ms k c Y) st0
    [("%i", .int o), ("%block", .bool true), ("self", .ref "Enumerator" b), ("%a", .int o)]
    (by simp [WiFrame, List.lookup, blockMarker]) J0 Q0 hPb hst
    (fun i s e ⟨E, F, hF, h1, h2, h3, hJ⟩ => ⟨E, F, hF, h1, h2, h3, hJe _ _ e hJ⟩)
    (fun i s t ⟨E, F, hF, h1, h2, h3, hJ⟩ => ⟨E, F, hF, h1, h2, h3, hJh _ _ t hJ⟩)
    hJ00 (by
      intro i hi s v ⟨E, F, hF, hm, hx, hy, hJs⟩ hus hR
      rcases hY i hi { env := (E.set "%x" v).set "%y" (.int (o + i)), out := s.out, heap := s.heap, frames := F } v
          (hJe _ _ _ hJs) hus hR with
        ⟨v', s2, hY2, he2, hu2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hQ⟩ | ⟨cl, m, rv, s2, hY2, hQ⟩
      · left
        exact ⟨v', { s2 with env := s.env, frames := E :: s2.frames }, fwdBlk2_ok hm hx hy hF hY2 he2, rfl, hu2,
          E, s2.frames, rfl, hm, hx, hy, by simpa using hJe _ _ s.env hJ2⟩
      · right; left
        exact ⟨d, w, _, fwdBlk2_brk hm hF hY2, by simp [st0]; omega,
          fun _ => .inl ⟨d, w, rfl, hd, fun E'' => by simpa using hQ E''⟩⟩
      · right; right
        obtain ⟨E', hrun⟩ := fwdBlk2_exc (call := table ms (k + 5)) (c0 := c) hm hF hY2
        exact ⟨cl, m, rv, _, hrun, fun E => .inr ⟨cl, m, rv, rfl, fun E'' => by simpa using hQ E''⟩⟩)
  obtain ⟨h1, h2, h3⟩ := hms0
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEach]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE false) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs17 : caseSelect c.mode (Value.sym "with_index") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 17 := by
    cases c.mode <;> rfl
  simp only [hcs17, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE false)) _ 17 (by decide)]
  rw [show (enumrKinds.map (enumrCallE false))[17]'_ = _ from enumrCallE_with_index_self]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg, denoteArgs_cons,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hFW : yieldBlkO _ _ _ = FW
  have hFW' : wiFwdBlk ms k c Y = FW := by
    rw [← hFW]; congr 1
  clear hFW
  obtain ⟨w1, w2, w3⟩ := hms1
  simp only [callBlockO]
  rw [show k + 5 = (k + 4) + 1 by omega, table_succ]
  simp only [blockName] at w1 w2 w3 ⊢
  simp [invokeO, w1, w2, w3, procCallName, builtinEnumTarget_wiEach]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  have hpr2 : (enumrWithIndexE (.var cmpA)).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [enumrWithIndexE, denote, rubym, liftE, Env.set, enumI, blockGivenM, blockMarker, List.lookup, cmpA,
    selfVal, evalSelf, denoteArgs_nil, bindO, catchRetO, selfKey, isAM]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  have hYB' : yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 4)) wiBodyE { c with blk := some FW }) = YB := by
    rw [← hYB]; congr 1; simp [wiBodyE, denote, rubym, enumI]
  subst hYB' hFW'
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  rcases hcase with ⟨v', rfl, hu, E, F, hF, -, -, -, hJn⟩ | ⟨d, w, rfl, -, (⟨d', w', he, hd, hQ⟩ | ⟨_, _, _, he, _⟩)⟩ |
      ⟨cl, m, rv, rfl, hQ⟩
  · erw [hrun]
    simp only [popFrameO, hF]
    exact ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, hu, by simpa using hJe _ _ st.env hJn⟩⟩
  · cases he
    erw [hrun]
    simp only [show d ≠ st.frames.length by omega, ↓reduceIte]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ (s'.frames.headD E0)⟩⟩
  · cases he
  · erw [hrun]
    simp only [excFix_exc]
    refine ⟨_, _, rfl, .inr ⟨_, rfl, ?_⟩⟩
    rcases hQ st.env with ⟨_, _, he, _⟩ | ⟨_, _, _, he, hQ'⟩
    · cases he
    · cases he
      simpa [popFrameSt] using hQ' (s'.frames.headD E0)

/-- **Enumerator の `with_index(o)` の一般の仕様（例外で抜けてよい形）**: 番地 `a` の Enumerator の `%each_pack` が値 `R0 i` を
順に渡す（`ChunkStopsE`）なら、`with_index(o) { |v, i| ... }` は `i` 番目の値と添字 `o + i` をブロックに渡す。ブロックは成功して
進むか、`break` か例外で抜けてよい。`enumr_with_index_untilW` の、正常に終わっても途中で抜けてもよい形。 -/
theorem enumr_with_index_stopsE {W : Nat → Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {Pa : Heap → Prop}
    {R0 : Nat → Heap → Value → Prop} {o : Int}
    (hms : NoDef ms "Enumerator#with_index&")
    (hb : ChunkStopsE W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => Pa s.heap) h n R0)
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hPa : Pa st.heap) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R0 i s.heap v →
      (∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v, .int (o + i)] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" a, .int o] { c with blk := some Y } st =
        (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
  obtain ⟨r, s', hrun, hcase⟩ := wi_core_stopsE hb hfit Y st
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
  rcases hcase with ⟨v', rfl, hu, hJn⟩ | ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
  · erw [hrun]
    exact ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, hu, by simpa using hJe _ _ st.env hJn⟩⟩
  · erw [hrun]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩
  · erw [hrun]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩

/-! ## 配列と Range の当てはめ -/

/-- **配列の `each` の Enumerator の `with_index(o)` の Enumerator の `each`**: 番地 `b` の Enumerator が番地 `p` の配列 `xs` の
`each` を覚えていれば、`xs.each.with_index(o).each { |x, i| ... }` は `xs[i]` と添字 `o + i` をブロックに渡す（`enumr_wi_each_stopsE` に
`arr_enum_chunkStopsE` を重ねる）。ブロックは配列 `p` を書き換えない。 -/
theorem arr_wi_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b p : Nat} {o : Int} {xs : List Value} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Enumerator#%with_index_each&")
    (hms2 : NoDef ms "Enumerator#%each_pack&") (hpW : ¬ W p)
    (hp : arrGet h p = some xs) (hfuel : xs.length < c.fuel) (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hP : WiRecv st.heap a b o) (hPb : ArrEnumRecv st.heap b p) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < xs.length) s v, J i s → HeapUpd W h s.heap → seqR xs i s.heap v →
      (∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v, .int (o + i)] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J xs.length s') ∨ (∃ e, r = .error e ∧ Q e s')) :=
  enumr_wi_each_stopsE (Pb := fun H => ArrEnumRecv H b p) hms0 hms1
    (fun y st J Q hP hst hJe _ hJ0 hy => arr_enum_chunkStopsE (k := k + 2) (.inl rfl) hms2 hpW hp hfuel y st J Q hP hst hJe hJ0
      (fun i hi s v hJs hu hR => (hy i hi s v hJs hu hR).imp id (Or.imp (fun ⟨d, w, s', h1, _, h3⟩ => ⟨d, w, s', h1, h3⟩) id)))
    hfit Y st J Q hP hPb hst hJe hJh hJ0 hY

/-- **Range の `each` の Enumerator の `with_index(o)` の Enumerator の `each`**: 番地 `b` の Enumerator が Range `lo..up`（`x` なら
`lo...up`）の `each` を覚えていれば、`(lo..up).each.with_index(o).each { |x, i| ... }` は `lo + i` と添字 `o + i` をブロックに渡す
（`enumr_wi_each_stopsE` に `range_enum_chunkStopsE` を重ねる）。 -/
theorem range_wi_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b : Nat} {o lo up : Int} {x : Bool} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Enumerator#%with_index_each&")
    (hms2 : NoDef ms "Enumerator#%each_pack&")
    (hfuel : rangeLen lo up x < c.fuel) (hfit : ∀ j : Nat, j ≤ rangeLen lo up x → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hP : WiRecv st.heap a b o) (hPb : EnumRecv st.heap b (.range lo up x)) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < rangeLen lo up x) s v, J i s → HeapUpd W h s.heap → seqR (rangeVals lo up x) i s.heap v →
      (∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v, .int (o + i)] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J (rangeLen lo up x) s') ∨ (∃ e, r = .error e ∧ Q e s')) :=
  enumr_wi_each_stopsE (Pb := fun H => EnumRecv H b (.range lo up x)) hms0 hms1
    (fun y st J Q hP hst hJe _ hJ0 hy => range_enum_chunkStopsE (k := k + 2) (.inl rfl) hms2 hfuel y st J Q hP hst hJe hJ0
      (fun i hi s v hJs hu hR => (hy i hi s v hJs hu hR).imp id (Or.imp (fun ⟨d, w, s', h1, _, h3⟩ => ⟨d, w, s', h1, h3⟩) id)))
    hfit Y st J Q hP hPb hst hJe hJh hJ0 hY

/-! ## 元の Enumerator が `break` でだけ抜ける形（`ChunkStopsW`）

`n.times` や、それを `reverse_each` で包んだ Enumerator（`times_packStopsW`・`revChain_chunkStopsL`）は、ブロックが例外で抜ける
場合を述べない `ChunkStopsW` の形で値を渡す。そのときは、利用者のブロックも成功して進むか `break` で抜けるだけの形になる。 -/

/-- `wi_core_stopsE` の `ChunkStopsW` 版。 -/
theorem wi_core_stopsW {W : Nat → Prop} {ms : Methods} {k b n : Nat} {c : Ctx} {h : Heap} {Pb : Heap → Prop}
    {R0 : Nat → Heap → Value → Prop} {o : Int}
    (hb : ChunkStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun s => Pb s.heap) h n R0)
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j))
    (Y : Blk) (st : St) (E1 : Env) (hE1 : WiFrame o 0 E1)
    (J : Nat → St → Prop) (Q : Error → St → Prop) (hPb : Pb st.heap) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R0 i s.heap v →
      (∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E })) :
    ∃ r s', callBlockO (table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
        { c with blk := some (yieldBlkO [enumX] [enumX, enumY, cmpVar]
          (denote (table ms (k + 4)) wiBodyE { c with blk := some Y })) })
        (St.mk E1 st.out st.heap st.frames) = (r, s') ∧
      ((∃ v', r = .ok v' ∧ HeapUpd W h s'.heap ∧ J n s') ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s')) := by
  generalize hYB : yieldBlkO _ _ _ = YB
  let J' : Nat → St → Prop := fun i s => ∃ E F, s.frames = E :: F ∧ WiFrame o i E ∧ J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧
    ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }
  have hJ'0 : J' 0 (St.mk E1 st.out st.heap (E1 :: st.frames)) :=
    ⟨E1, st.frames, rfl, hE1, by simpa using hJe _ _ E1 hJ0⟩
  obtain ⟨r, s', hrun, hcase⟩ := hb YB (St.mk E1 st.out st.heap (E1 :: st.frames)) J' Q' hPb hst
    (fun i s e ⟨E, F, hF, h1, hJ⟩ => ⟨E, F, hF, h1, hJe _ _ e hJ⟩)
    (fun i s t ⟨E, F, hF, h1, hJ⟩ => ⟨E, F, hF, h1, hJh _ _ t hJ⟩)
    hJ'0 (by
      intro i hi s v ⟨E, F, hF, hE, hJs⟩ hus hR
      subst hYB
      rcases hY i hi { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } v (hJe _ _ _ hJs) hus hR with
        ⟨v', s2, hY2, he2, hu2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hQ⟩
      · left
        have hfi : Fits c.mode (o + i + 1) := by
          have := hfit (i + 1) (by omega); simpa [Int.add_assoc] using this
        obtain ⟨E', hrun, hE'⟩ := wiBody_ok (ms := ms) (k := k) hfi hF hE hY2 (by simpa using he2)
        exact ⟨_, _, hrun, rfl, hu2, E', s2.frames, rfl, hE', by simpa using hJe _ _ s.env hJ2⟩
      · right
        obtain ⟨E', hrun⟩ := wiBody_brk (ms := ms) (k := k) (c := c) hF hE hY2
        exact ⟨d, w, _, hrun, by simp; omega, fun _ => ⟨d, w, rfl, hd, fun E'' => by simpa using hQ E''⟩⟩)
  rcases hcase with ⟨v', rfl, -, hu, E, F, hF, -, hJn⟩ | ⟨e, rfl, d, w, rfl, hd, hQ⟩
  · exact ⟨_, _, callBlockO_ok (st := St.mk E1 st.out st.heap st.frames) hrun hF,
      .inl ⟨v', rfl, hu, by simpa using hJe _ _ E hJn⟩⟩
  · exact ⟨_, _, callBlockO_brkOut_ne (st := St.mk E1 st.out st.heap st.frames) hrun (by simp; omega),
      .inr ⟨d, w, rfl, hd, by simpa [popFrameSt] using hQ (s'.frames.headD E1)⟩⟩

/-- **`with_index(o)` の Enumerator の `each` の一般の仕様（`ChunkStopsW` の形）**: `enumr_wi_each_stopsE` の、元の Enumerator の
`%each_pack` が `ChunkStopsW` の形（`n.times` やそれを `reverse_each` で包んだもの）で、ブロックが例外で抜けない場合。 -/
theorem enumr_wi_each_stopsW {W : Nat → Prop} {ms : Methods} {k a b n : Nat} {c : Ctx} {h : Heap} {Pb : Heap → Prop}
    {R0 : Nat → Heap → Value → Prop} {o : Int}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Enumerator#%with_index_each&")
    (hb : ChunkStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun s => Pb s.heap) h n R0)
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hP : WiRecv st.heap a b o) (hPb : Pb st.heap) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R0 i s.heap v →
      (∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E })) :
    ∃ r s', table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
  obtain ⟨fs, hf, hrecv, hmeth, harg⟩ := hP
  let E0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let st0 : St := ⟨E0, st.out, st.heap, E0 :: st.frames⟩
  let J0 : Nat → St → Prop := fun i s => ∃ E F, s.frames = E :: F ∧
    List.lookup blockMarker E = some (.bool true) ∧ List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧
    J i { s with frames := F }
  let Q0 : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧
    ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }
  have hJ00 : J0 0 st0 := ⟨E0, st.frames, rfl, rfl, rfl, rfl, by simpa using hJe _ _ E0 hJ0⟩
  obtain ⟨r, s', hrun, hcase⟩ := wi_core_stopsW hb hfit (wiFwdBlk ms k c Y) st0
    [("%i", .int o), ("%block", .bool true), ("self", .ref "Enumerator" b), ("%a", .int o)]
    (by simp [WiFrame, List.lookup, blockMarker]) J0 Q0 hPb hst
    (fun i s e ⟨E, F, hF, h1, h2, h3, hJ⟩ => ⟨E, F, hF, h1, h2, h3, hJe _ _ e hJ⟩)
    (fun i s t ⟨E, F, hF, h1, h2, h3, hJ⟩ => ⟨E, F, hF, h1, h2, h3, hJh _ _ t hJ⟩)
    hJ00 (by
      intro i hi s v ⟨E, F, hF, hm, hx, hy, hJs⟩ hus hR
      rcases hY i hi { env := (E.set "%x" v).set "%y" (.int (o + i)), out := s.out, heap := s.heap, frames := F } v
          (hJe _ _ _ hJs) hus hR with
        ⟨v', s2, hY2, he2, hu2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hQ⟩
      · left
        exact ⟨v', { s2 with env := s.env, frames := E :: s2.frames }, fwdBlk2_ok hm hx hy hF hY2 he2, rfl, hu2,
          E, s2.frames, rfl, hm, hx, hy, by simpa using hJe _ _ s.env hJ2⟩
      · right
        exact ⟨d, w, _, fwdBlk2_brk hm hF hY2, by simp [st0]; omega,
          fun _ => ⟨d, w, rfl, hd, fun E'' => by simpa using hQ E''⟩⟩)
  obtain ⟨h1, h2, h3⟩ := hms0
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEach]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE false) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs17 : caseSelect c.mode (Value.sym "with_index") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 17 := by
    cases c.mode <;> rfl
  simp only [hcs17, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE false)) _ 17 (by decide)]
  rw [show (enumrKinds.map (enumrCallE false))[17]'_ = _ from enumrCallE_with_index_self]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg, denoteArgs_cons,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hFW : yieldBlkO _ _ _ = FW
  have hFW' : wiFwdBlk ms k c Y = FW := by
    rw [← hFW]; congr 1
  clear hFW
  obtain ⟨w1, w2, w3⟩ := hms1
  simp only [callBlockO]
  rw [show k + 5 = (k + 4) + 1 by omega, table_succ]
  simp only [blockName] at w1 w2 w3 ⊢
  simp [invokeO, w1, w2, w3, procCallName, builtinEnumTarget_wiEach]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  have hpr2 : (enumrWithIndexE (.var cmpA)).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [enumrWithIndexE, denote, rubym, liftE, Env.set, enumI, blockGivenM, blockMarker, List.lookup, cmpA,
    selfVal, evalSelf, denoteArgs_nil, bindO, catchRetO, selfKey, isAM]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  have hYB' : yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 4)) wiBodyE { c with blk := some FW }) = YB := by
    rw [← hYB]; congr 1; simp [wiBodyE, denote, rubym, enumI]
  subst hYB' hFW'
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  rcases hcase with ⟨v', rfl, hu, E, F, hF, -, -, -, hJn⟩ | ⟨d, w, rfl, -, d', w', he, hd, hQ⟩
  · erw [hrun]
    simp only [popFrameO, hF]
    exact ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, hu, by simpa using hJe _ _ st.env hJn⟩⟩
  · cases he
    erw [hrun]
    simp only [show d ≠ st.frames.length by omega, ↓reduceIte]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ (s'.frames.headD E0)⟩⟩

/-- **`n.times` の Enumerator の `with_index(o)` の Enumerator の `each`**: 番地 `b` の Enumerator が `n.times` を覚えていれば、
`n.times.with_index(o).each { |x, i| ... }` は `x = i`（`timesVals n` の `i` 番目）と添字 `o + i` をブロックに渡す
（`enumr_wi_each_stopsW` に `times_packStopsW` を重ねる）。ブロックは `b` を書き換えない。 -/
theorem times_wi_each_stopsW {W : Nat → Prop} {ms : Methods} {k a b : Nat} {o n : Int} {fs : List (String × Value)} {c : Ctx}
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
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E })) :
    ∃ r s', table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J (timesVals n).length s') ∨
        (∃ e, r = .error e ∧ Q e s')) :=
  enumr_wi_each_stopsW (Pb := fun _ => True) hms0 hms1
    (fun y st J Q _ => times_packStopsW (k := k + 2) hms hbW hf hrecv hmeth hfuel y st J Q)
    hfit Y st J Q hP trivial hst hJe hJh hJ0 hY

end SpinelSem
