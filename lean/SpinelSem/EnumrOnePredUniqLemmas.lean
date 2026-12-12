import SpinelSem.EnumrOneUniqLemmas
import SpinelSem.EnumrTwoPredLemmas
import SpinelSem.TmpWriteReadProtocol

/-!
# 値を1つ渡す Enumerator の `any?`・`all?`・`none?`・`uniq`（例外のあとも番地が戻る形）

docs/decisions/2026-12-10-one-value-pred-uniq-tx.md。`each`・`each_slice`・`each_cons` など、受けた値をそのまま渡すメソッドを覚えた
Enumerator（`ValsOther`）の `any?`・`all?`・`none?`・`uniq` を、`%each_pack` が回しているあいだだけ番地を書き換えて `break` や例外の
あとも戻す形（`ChunkStopsETX`。Hash の Enumerator）で述べる。`enumr_pred_twoTX`・`enumr_uniq_twoTX` の、値を分けない形。

- `enumr_pred_TXBSG`: `any?`・`all?`・`none?` を、ブロックが受け手の Hash の値を書き換えてよく、`%each_pack` が読む組を呼ぶ側の
  不変条件が決める約束（`ChunkStopsETXSG`。docs/decisions/2026-12-11-hash-slice-cons-pred-rewrite.md）で述べる一般の形
- `enumr_pred_TXB`: `any?`・`all?`・`none?`（本体 `enumrPredBody f b0 stopT`）。利用者のブロックが `break` で抜けてもよい
  （docs/decisions/2026-12-10-one-value-pred-break.md）。`enumr_pred_TX` はブロックが `break` で抜けない系
- `enumr_uniq_TX`: `uniq { ... }`。`enumr_uniq_one` は `T`・`B`・`X` が空の系
-/

namespace SpinelSem

/-- **値を1つ渡す Enumerator の `any?`・`all?`・`none?` の一般の仕様（読む組を呼ぶ側が決める形）**: `enumr_pred_TXB` を、
ブロックが受け手の Hash の値を書き換えてよく、`%each_pack` が読む組を呼ぶ側の不変条件が決める約束（`ChunkStopsETXSG`。
docs/decisions/2026-12-11-hash-slice-cons-pred-rewrite.md）に広げた形。ブロックと呼び出しは `SR` を保ち、`J`・`T`・`Q` は `TR` を満たす
`TW` の書き換えで崩れず、`J i` が成り立つ状態のヒープで `G i` が成り立つ。`enumr_pred_TXB` はその系。 -/
theorem enumr_pred_TXBSG {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 TW : Nat → Prop} {SR TR : Heap → Heap → Prop} {G : Nat → Heap → Prop} {P : St → Prop} {g f : String} {b0 stopT : Bool}
    (htgt : builtinEnumTarget? g =
      some (enumMethod "Enumerator" f [cmpA] [enumOptU] (enumrValsE (enumrPredBody f b0 stopT)), true))
    (hg : g ≠ procCallName) (hms : NoDef ms g) (hvo : ValsOther h a) (hP : ∀ s : St, s.heap = h → P s)
    (hSR0 : SR h h) (hpack : ChunkStopsETXSG B X W0 TW SR TR G
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (T : St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJT : ∀ i s (H : Heap), J i s → HeapUpd TW s.heap H → TR s.heap H → J i { s with heap := H })
    (hTe : ∀ s (e : Env), T s → T { s with env := e })
    (hTT : ∀ s (H : Heap), T s → HeapUpd TW s.heap H → TR s.heap H → H.length = s.heap.length → T { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd TW s.heap H → TR s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hG : ∀ i s, J i s → G i s.heap) (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → HeapUpd (fun j => W0 j ∨ TW j) h s.heap → R i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap ∧ (v'.truthy = stopT → T s') ∧ (v'.truthy ≠ stopT → J (i + 1) s')) ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', Y [v] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) g [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((r = .ok (.bool b0) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ SR h s'.heap ∧ J n s') ∨
        (r = .ok (.bool !b0) ∧ s'.env = st.env ∧ HeapUpd (fun j => W0 j ∨ TW j) h s'.heap ∧ (B → HeapUpd W0 h s'.heap ∧ SR h s'.heap) ∧ T s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s' ∧ (X → HeapUpd W0 h s'.heap ∧ SR h s'.heap)) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧ (B → HeapUpd W0 h s'.heap ∧ SR h s'.heap))) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hv := hvo.denote_eq
  subst hst
  have hv' : ∀ call body c' E out fr, curRef E = some a → denote call (enumrValsE body) c' ⟨E, out, st.heap, fr⟩ =
      denote call body c' ⟨E, out, st.heap, fr⟩ :=
    fun call body c' E out fr hE => hv _ _ _ _ hE rfl
  have hpr : (enumrValsE (enumrPredBody f b0 stopT)).hasProcRet = false := by
    cases b0 <;> cases stopT <;> rfl
  rw [table_succ]
  simp [invokeO, h1, h2, h3, hg, htgt]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [Methods.find?, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, defaultsPrefix, Expr.hasProcRet, hpr]
  cases stopT <;>
  simp [enumrPredBody, enumPredM, enumPatCallE, predStopE, enumMethod, enumFoldE, enumEachE, enumCondE, outOfModelE, enumOptU, Expr.eachTo,
    denote, rubym, Env.set, selfKey, blockMarker, List.lookup, cmpA, enumU, hv', curRef, ctorKey, enumX,
    enumR, selfVal, evalSelf, liftE, denoteArgs_nil, Env.lookup, bindO, Expr.hasProcRet] <;>
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)] <;>
  simp only [blockM, methodKey] <;>
  generalize hYB : yieldBlkO _ _ _ = YB
  case false =>
    let E1 : Env := [("%r", Value.bool b0), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.ref "Enumerator" a)]
    let J' : Nat → St → Prop := fun i s => ∃ (E : Env) (F : List Env), s.frames = E :: F ∧ F.length = st.frames.length ∧
      List.lookup "%r" E = some (.bool b0) ∧ List.lookup blockMarker E = some (.bool true) ∧
      List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧ J i { s with frames := F }
    let Q' : Error → St → Prop := fun e s => (∃ cl msg rv, e = .exc cl msg rv ∧
        ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∨
      (e = .brkOut st.frames.length .nil ∧ ∃ (E : Env) (F : List Env), s.frames = E :: F ∧
        List.lookup "%r" E = some (.bool !b0) ∧ HeapUpd (fun j => W0 j ∨ TW j) st.heap s.heap ∧ T { s with frames := F }) ∨
      (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail })
    let S0 : St := St.mk E1 st.out st.heap (E1 :: st.frames)
    have hJ'0 : J' 0 S0 := by
      refine ⟨E1, st.frames, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      have := hJe _ _ E1 hJ0
      simpa using this
    have hJ'e : ∀ i s (e : Env), J' i s → J' i { s with env := e } :=
      fun i s e ⟨E, F, hF, h0, h1, h2, h3, h4, h5, hJ⟩ => ⟨E, F, hF, h0, h1, h2, h3, h4, h5, hJe _ _ e hJ⟩
    have hJ'T : ∀ i s (H : Heap), J' i s → HeapUpd TW s.heap H → TR s.heap H → J' i { s with heap := H } :=
      fun i s H ⟨E, F, hF, h0, h1, h2, h3, h4, h5, hJ⟩ hu ht => ⟨E, F, hF, h0, h1, h2, h3, h4, h5, hJT _ _ H hJ hu ht⟩
    have hQ'T : ∀ e s (H : Heap), Q' e s → HeapUpd TW s.heap H → TR s.heap H → H.length = s.heap.length → Q' e { s with heap := H } :=
      fun e s H hQ hu ht hl => hQ.elim
        (fun ⟨cl, msg, rv, he, hQ⟩ => .inl ⟨cl, msg, rv, he, fun E => hQT _ _ H (hQ E) hu ht hl⟩)
        (fun hQ => hQ.elim
          (fun ⟨he, E, F, hF, hr, hW, hTs⟩ => .inr (.inl ⟨he, E, F, hF, hr, hW.trans (hu.mono fun _ h => .inr h), hTT _ H hTs hu ht hl⟩))
          (fun ⟨d, w, he, hd, hQ⟩ => .inr (.inr ⟨d, w, he, hd, fun E => hQT _ _ H (hQ E) hu ht hl⟩)))
    have hstep : ∀ i (_ : i < n) s v, J' i s → HeapUpd (fun j => W0 j ∨ TW j) st.heap s.heap → R i s.heap v →
        (∃ v' s', YB [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap ∧ J' (i + 1) s') ∨
        (∃ d w s', YB [v] s = (.error (.brkOut d w), s') ∧ d < S0.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧ ∀ E : Env, Q' (.brkOut d w) { s' with env := E }) ∨
        (∃ cl msg rv s', YB [v] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
          ∀ E : Env, Q' (.exc cl msg rv) { s' with env := E }) := by
      intro i hi s v ⟨E, F, hF, hFl, hr, hm, hx, hy, hc, hJs⟩ hus hR
      have hJ1 : J i { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      rcases hY i hi _ v hJ1 hus hR with ⟨v', s2, hY2, he2, hfl2, hu2, hsr2, hT2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hB2, hQ⟩ |
        ⟨cl, msg, rv, s2, hY2, hX2, hQ⟩
      · simp at he2 hfl2
        by_cases hs : v'.truthy = false
        · -- 止める: `%r` を `!b0` にして `break`
          right; left
          refine ⟨F.length, .nil, St.mk s.env s2.out s2.heap
            (restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" v).set "%r" (.bool !b0)) :: s2.frames),
            ?_, by simp [S0, E1, hFl], fun _ => ⟨hu2, hsr2⟩, fun E' => .inr (.inl ⟨by rw [hFl], _, s2.frames, rfl, ?_, hus.trans (hu2.mono fun _ h => .inl h), ?_⟩)⟩
          · subst hYB
            rw [yieldBlkO_cons hF]
            simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
              blockGivenM_run, hm1, yieldM, yieldO, hY2, he2, hs, breakM, RubyM.throw]
          · simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]; simp [lookup_set_self]
          · have := hTe _ E' (hT2 hs)
            simpa using this
        · have hs' : v'.truthy = !false := by revert hs; cases v'.truthy <;> simp
          left
          refine ⟨.nil, St.mk s.env s2.out s2.heap
            (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, hu2, hsr2, ?_⟩
          · subst hYB
            rw [yieldBlkO_cons hF]
            simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
              blockGivenM_run, hm1, yieldM, yieldO, hY2, he2, hs']
          · refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, rfl, by rw [hfl2, hFl],
              ?_, ?_, ?_, ?_, ?_, ?_⟩
            all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
            · simp [lookup_set_ne, hr]
            · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
            · simp
            · simp
            · simp
            · have := hJe _ _ s.env (hJ2 hs)
              simpa using this
      · right; left
        refine ⟨d, w, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
          by simp [S0]; omega, hB2, fun E' => .inr (.inr ⟨d, w, rfl, hd, fun E'' => by simpa using hQ E''⟩)⟩
        subst hYB
        rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
          blockGivenM_run, hm1, yieldM, yieldO, hY2]
      · right; right
        refine ⟨cl, msg, rv, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
          hX2, fun E' => .inl ⟨cl, msg, rv, rfl, fun E'' => by simpa using hQ E''⟩⟩
        subst hYB
        rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
          blockGivenM_run, hm1, yieldM, yieldO, hY2]
    obtain ⟨r, s', hrun, hcase⟩ := hpack YB S0 J' Q' (hP _ rfl) (HeapUpd.refl _ _) hSR0 hJ'e hJ'T hQ'T
      (fun i s ⟨_, F, _, _, _, _, _, _, _, hJ⟩ => hG i { s with frames := F } hJ) hJ'0 hstep
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    rcases hcase with ⟨v', rfl, he', hu, hsr, E, F, hF, hFl, hr, hm, hx, hy, hc, hJn⟩ |
      ⟨e, rfl, ⟨cl, msg, rv, rfl, hQ⟩ | ⟨rfl, E, F, hF, hr, hu, hT⟩ | ⟨d, w, rfl, hd, hQ⟩, hB, hX⟩
    · have hcb := callBlockO_ok (st := St.mk E1 st.out st.heap st.frames) hrun hF
      erw [hcb]
      simp only [hr]
      refine ⟨_, _, rfl, .inl ⟨rfl, rfl, hu, hsr, ?_⟩⟩
      have := hJe _ _ st.env hJn
      simpa using this
    · have hcb := callBlockO_exc (st := St.mk E1 st.out st.heap st.frames) hrun
      erw [hcb]
      simp only [excFix_exc]
      refine ⟨_, _, rfl, .inr (.inr (.inl ⟨cl, msg, rv, rfl, ?_, fun hx => hX hx cl msg rv rfl⟩))⟩
      simpa [popFrameSt] using hQ (s'.frames.headD E1)
    · have hcb := callBlockO_brkOut (st := St.mk E1 st.out st.heap st.frames) hrun hF
      erw [hcb]
      simp only [hr]
      refine ⟨_, _, rfl, .inr (.inl ⟨rfl, rfl, hu, fun hb => hB hb _ _ rfl, ?_⟩)⟩
      have := hTe _ st.env hT
      simpa using this
    · have hcb := callBlockO_brkOut_ne (st := St.mk E1 st.out st.heap st.frames) hrun (Nat.ne_of_lt hd)
      erw [hcb]
      refine ⟨_, _, rfl, .inr (.inr (.inr ⟨d, w, rfl, hd, ?_, fun hb => hB hb d w rfl⟩))⟩
      simpa [popFrameSt] using hQ (s'.frames.headD E1)
  case true =>
    let E1 : Env := [("%r", Value.bool b0), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.ref "Enumerator" a)]
    let J' : Nat → St → Prop := fun i s => ∃ (E : Env) (F : List Env), s.frames = E :: F ∧ F.length = st.frames.length ∧
      List.lookup "%r" E = some (.bool b0) ∧ List.lookup blockMarker E = some (.bool true) ∧
      List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧ J i { s with frames := F }
    let Q' : Error → St → Prop := fun e s => (∃ cl msg rv, e = .exc cl msg rv ∧
        ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∨
      (e = .brkOut st.frames.length .nil ∧ ∃ (E : Env) (F : List Env), s.frames = E :: F ∧
        List.lookup "%r" E = some (.bool !b0) ∧ HeapUpd (fun j => W0 j ∨ TW j) st.heap s.heap ∧ T { s with frames := F }) ∨
      (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail })
    let S0 : St := St.mk E1 st.out st.heap (E1 :: st.frames)
    have hJ'0 : J' 0 S0 := by
      refine ⟨E1, st.frames, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      have := hJe _ _ E1 hJ0
      simpa using this
    have hJ'e : ∀ i s (e : Env), J' i s → J' i { s with env := e } :=
      fun i s e ⟨E, F, hF, h0, h1, h2, h3, h4, h5, hJ⟩ => ⟨E, F, hF, h0, h1, h2, h3, h4, h5, hJe _ _ e hJ⟩
    have hJ'T : ∀ i s (H : Heap), J' i s → HeapUpd TW s.heap H → TR s.heap H → J' i { s with heap := H } :=
      fun i s H ⟨E, F, hF, h0, h1, h2, h3, h4, h5, hJ⟩ hu ht => ⟨E, F, hF, h0, h1, h2, h3, h4, h5, hJT _ _ H hJ hu ht⟩
    have hQ'T : ∀ e s (H : Heap), Q' e s → HeapUpd TW s.heap H → TR s.heap H → H.length = s.heap.length → Q' e { s with heap := H } :=
      fun e s H hQ hu ht hl => hQ.elim
        (fun ⟨cl, msg, rv, he, hQ⟩ => .inl ⟨cl, msg, rv, he, fun E => hQT _ _ H (hQ E) hu ht hl⟩)
        (fun hQ => hQ.elim
          (fun ⟨he, E, F, hF, hr, hW, hTs⟩ => .inr (.inl ⟨he, E, F, hF, hr, hW.trans (hu.mono fun _ h => .inr h), hTT _ H hTs hu ht hl⟩))
          (fun ⟨d, w, he, hd, hQ⟩ => .inr (.inr ⟨d, w, he, hd, fun E => hQT _ _ H (hQ E) hu ht hl⟩)))
    have hstep : ∀ i (_ : i < n) s v, J' i s → HeapUpd (fun j => W0 j ∨ TW j) st.heap s.heap → R i s.heap v →
        (∃ v' s', YB [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap ∧ J' (i + 1) s') ∨
        (∃ d w s', YB [v] s = (.error (.brkOut d w), s') ∧ d < S0.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧ ∀ E : Env, Q' (.brkOut d w) { s' with env := E }) ∨
        (∃ cl msg rv s', YB [v] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
          ∀ E : Env, Q' (.exc cl msg rv) { s' with env := E }) := by
      intro i hi s v ⟨E, F, hF, hFl, hr, hm, hx, hy, hc, hJs⟩ hus hR
      have hJ1 : J i { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      rcases hY i hi _ v hJ1 hus hR with ⟨v', s2, hY2, he2, hfl2, hu2, hsr2, hT2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hB2, hQ⟩ |
        ⟨cl, msg, rv, s2, hY2, hX2, hQ⟩
      · simp at he2 hfl2
        by_cases hs : v'.truthy = true
        · -- 止める: `%r` を `!b0` にして `break`
          right; left
          refine ⟨F.length, .nil, St.mk s.env s2.out s2.heap
            (restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" v).set "%r" (.bool !b0)) :: s2.frames),
            ?_, by simp [S0, E1, hFl], fun _ => ⟨hu2, hsr2⟩, fun E' => .inr (.inl ⟨by rw [hFl], _, s2.frames, rfl, ?_, hus.trans (hu2.mono fun _ h => .inl h), ?_⟩)⟩
          · subst hYB
            rw [yieldBlkO_cons hF]
            simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
              blockGivenM_run, hm1, yieldM, yieldO, hY2, he2, hs, breakM, RubyM.throw]
          · simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]; simp [lookup_set_self]
          · have := hTe _ E' (hT2 hs)
            simpa using this
        · have hs' : v'.truthy = !true := by revert hs; cases v'.truthy <;> simp
          left
          refine ⟨.nil, St.mk s.env s2.out s2.heap
            (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, hu2, hsr2, ?_⟩
          · subst hYB
            rw [yieldBlkO_cons hF]
            simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
              blockGivenM_run, hm1, yieldM, yieldO, hY2, he2, hs']
          · refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, rfl, by rw [hfl2, hFl],
              ?_, ?_, ?_, ?_, ?_, ?_⟩
            all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
            · simp [lookup_set_ne, hr]
            · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
            · simp
            · simp
            · simp
            · have := hJe _ _ s.env (hJ2 hs)
              simpa using this
      · right; left
        refine ⟨d, w, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
          by simp [S0]; omega, hB2, fun E' => .inr (.inr ⟨d, w, rfl, hd, fun E'' => by simpa using hQ E''⟩)⟩
        subst hYB
        rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
          blockGivenM_run, hm1, yieldM, yieldO, hY2]
      · right; right
        refine ⟨cl, msg, rv, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
          hX2, fun E' => .inl ⟨cl, msg, rv, rfl, fun E'' => by simpa using hQ E''⟩⟩
        subst hYB
        rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
          blockGivenM_run, hm1, yieldM, yieldO, hY2]
    obtain ⟨r, s', hrun, hcase⟩ := hpack YB S0 J' Q' (hP _ rfl) (HeapUpd.refl _ _) hSR0 hJ'e hJ'T hQ'T
      (fun i s ⟨_, F, _, _, _, _, _, _, _, hJ⟩ => hG i { s with frames := F } hJ) hJ'0 hstep
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    rcases hcase with ⟨v', rfl, he', hu, hsr, E, F, hF, hFl, hr, hm, hx, hy, hc, hJn⟩ |
      ⟨e, rfl, ⟨cl, msg, rv, rfl, hQ⟩ | ⟨rfl, E, F, hF, hr, hu, hT⟩ | ⟨d, w, rfl, hd, hQ⟩, hB, hX⟩
    · have hcb := callBlockO_ok (st := St.mk E1 st.out st.heap st.frames) hrun hF
      erw [hcb]
      simp only [hr]
      refine ⟨_, _, rfl, .inl ⟨rfl, rfl, hu, hsr, ?_⟩⟩
      have := hJe _ _ st.env hJn
      simpa using this
    · have hcb := callBlockO_exc (st := St.mk E1 st.out st.heap st.frames) hrun
      erw [hcb]
      simp only [excFix_exc]
      refine ⟨_, _, rfl, .inr (.inr (.inl ⟨cl, msg, rv, rfl, ?_, fun hx => hX hx cl msg rv rfl⟩))⟩
      simpa [popFrameSt] using hQ (s'.frames.headD E1)
    · have hcb := callBlockO_brkOut (st := St.mk E1 st.out st.heap st.frames) hrun hF
      erw [hcb]
      simp only [hr]
      refine ⟨_, _, rfl, .inr (.inl ⟨rfl, rfl, hu, fun hb => hB hb _ _ rfl, ?_⟩)⟩
      have := hTe _ st.env hT
      simpa using this
    · have hcb := callBlockO_brkOut_ne (st := St.mk E1 st.out st.heap st.frames) hrun (Nat.ne_of_lt hd)
      erw [hcb]
      refine ⟨_, _, rfl, .inr (.inr (.inr ⟨d, w, rfl, hd, ?_, fun hb => hB hb d w rfl⟩))⟩
      simpa [popFrameSt] using hQ (s'.frames.headD E1)


/-- **値を1つ渡す Enumerator の `any?`・`all?`・`none?` の一般の仕様**: 番地 `a` の Enumerator が受けた値をそのまま渡すメソッドを
覚えていて（`ValsOther`）、`%each_pack` が `ChunkStopsETX` の形で `n` 個の値を順に渡すとき、メソッドは値 `v` をそのまま
`yield(v)` でブロック `Y` に渡す。ほかの前提と結論は `enumr_pred_twoTX` と同じ。ただし利用者のブロック `Y` は `break`（`d` は
呼び出し元より外の深さ）で抜けてもよく、そのときメソッドも同じ `break` で止まって `Q` を満たす。`%each_pack` が `break` のあとも
`TW` を戻すなら（`B`）、止まったときのヒープは `h` から `W0` だけを書き換えたもの
（docs/decisions/2026-12-10-one-value-pred-break.md）。`enumr_pred_TX` は `Y` が `break` で抜けない系。 -/
theorem enumr_pred_TXB {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 TW : Nat → Prop} {P : St → Prop} {g f : String} {b0 stopT : Bool}
    (htgt : builtinEnumTarget? g =
      some (enumMethod "Enumerator" f [cmpA] [enumOptU] (enumrValsE (enumrPredBody f b0 stopT)), true))
    (hg : g ≠ procCallName) (hms : NoDef ms g) (hvo : ValsOther h a) (hP : ∀ s : St, s.heap = h → P s)
    (hpack : ChunkStopsETX B X W0 TW
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (T : St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJT : ∀ i s (H : Heap), J i s → HeapUpd TW s.heap H → J i { s with heap := H })
    (hTe : ∀ s (e : Env), T s → T { s with env := e })
    (hTT : ∀ s (H : Heap), T s → HeapUpd TW s.heap H → H.length = s.heap.length → T { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd TW s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → HeapUpd (fun j => W0 j ∨ TW j) h s.heap → R i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        HeapUpd W0 s.heap s'.heap ∧ (v'.truthy = stopT → T s') ∧ (v'.truthy ≠ stopT → J (i + 1) s')) ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', Y [v] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) g [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((r = .ok (.bool b0) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ J n s') ∨
        (r = .ok (.bool !b0) ∧ s'.env = st.env ∧ HeapUpd (fun j => W0 j ∨ TW j) h s'.heap ∧ (B → HeapUpd W0 h s'.heap) ∧ T s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s' ∧ (X → HeapUpd W0 h s'.heap)) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧ (B → HeapUpd W0 h s'.heap))) := by
  obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXBSG (SR := fun _ _ => True) (TR := fun _ _ => True) (G := fun _ _ => True)
    htgt hg hms hvo hP trivial (chunkStopsETXSG_of_ETX hpack) Y st J T Q hst hJe (fun i s H hJ hu _ => hJT i s H hJ hu) hTe
    (fun s H hT hu _ hl => hTT s H hT hu hl) (fun e s H hQ hu _ hl => hQT e s H hQ hu hl) (fun _ _ _ => trivial) hJ0
    (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp
      (fun ⟨v', s', a1, a2, a3, a4, a5, a6⟩ => ⟨v', s', a1, a2, a3, a4, trivial, a5, a6⟩)
      (Or.imp (fun ⟨d, w, s', a1, a2, a3, a4⟩ => ⟨d, w, s', a1, a2, fun hb => ⟨a3 hb, trivial⟩, a4⟩)
        (fun ⟨cl, msg, rv, s', a1, a2, a3⟩ => ⟨cl, msg, rv, s', a1, fun hx => ⟨a2 hx, trivial⟩, a3⟩)))
  refine ⟨r, s', hrun, ?_⟩
  rcases hcase with ⟨a1, a2, a3, -, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨cl, msg, rv, a1, a2, a3⟩ | ⟨d, w, a1, a2, a3, a4⟩
  · exact .inl ⟨a1, a2, a3, a5⟩
  · exact .inr (.inl ⟨a1, a2, a3, fun hb => (a4 hb).1, a5⟩)
  · exact .inr (.inr (.inl ⟨cl, msg, rv, a1, a2, fun hx => (a3 hx).1⟩))
  · exact .inr (.inr (.inr ⟨d, w, a1, a2, a3, fun hb => (a4 hb).1⟩))
/-- **値を1つ渡す Enumerator の `any?`・`all?`・`none?` の一般の仕様（利用者のブロックが `break` で抜けない形）**:
`enumr_pred_TXB` の系。`Q` を「例外で、かつ `Q`」に絞って重ねると、`break` で止まる場合は起こらない。 -/
theorem enumr_pred_TX {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 TW : Nat → Prop} {P : St → Prop} {g f : String} {b0 stopT : Bool}
    (htgt : builtinEnumTarget? g =
      some (enumMethod "Enumerator" f [cmpA] [enumOptU] (enumrValsE (enumrPredBody f b0 stopT)), true))
    (hg : g ≠ procCallName) (hms : NoDef ms g) (hvo : ValsOther h a) (hP : ∀ s : St, s.heap = h → P s)
    (hpack : ChunkStopsETX B X W0 TW
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (T : St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJT : ∀ i s (H : Heap), J i s → HeapUpd TW s.heap H → J i { s with heap := H })
    (hTe : ∀ s (e : Env), T s → T { s with env := e })
    (hTT : ∀ s (H : Heap), T s → HeapUpd TW s.heap H → H.length = s.heap.length → T { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd TW s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → HeapUpd (fun j => W0 j ∨ TW j) h s.heap → R i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        HeapUpd W0 s.heap s'.heap ∧ (v'.truthy = stopT → T s') ∧ (v'.truthy ≠ stopT → J (i + 1) s')) ∨
      (∃ cl msg rv s', Y [v] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) g [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((r = .ok (.bool b0) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ J n s') ∨
        (r = .ok (.bool !b0) ∧ s'.env = st.env ∧ HeapUpd (fun j => W0 j ∨ TW j) h s'.heap ∧ (B → HeapUpd W0 h s'.heap) ∧ T s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s' ∧ (X → HeapUpd W0 h s'.heap))) := by
  let Q' : Error → St → Prop := fun e s => Q e s ∧ ∃ cl msg rv, e = .exc cl msg rv
  obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXB (B := B) (Q := Q') htgt hg hms hvo hP hpack Y st J T hst hJe hJT hTe hTT
    (fun e s H ⟨hq, he⟩ hu hl => ⟨hQT e s H hq hu hl, he⟩) hJ0
    (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp id
      (fun ⟨cl, msg, rv, s', h1, h2, h3⟩ => .inr ⟨cl, msg, rv, s', h1, h2, fun E => ⟨h3 E, cl, msg, rv, rfl⟩⟩))
  refine ⟨r, s', hrun, ?_⟩
  rcases hcase with h | h | ⟨cl, msg, rv, hr, ⟨hq, _⟩, hX⟩ | ⟨d, w, _, _, ⟨_, cl, msg, rv, he⟩, _⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨cl, msg, rv, hr, hq, hX⟩)
  · cases he

/-- **値を1つ渡す Enumerator の `uniq { ... }` の一般の仕様**: 番地 `a` の Enumerator が受けた値をそのまま渡すメソッドを覚えていて
（`ValsOther`）、`%each_pack` が `ChunkStopsETX` の形で `n` 個の値を順に渡すとき、`uniq` は値 `v` をそのまま `yield(v)` でブロック `Y`
に渡し、`Z` は「受けた値とキー」の組の列になる。ほかの前提と結論は `enumr_uniq_twoTX` と同じ。 -/
theorem enumr_uniq_TX {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 T : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#uniq&") (hvo : ValsOther h a) (hW0 : ∀ j, W0 j → j < h.length) (hT : ∀ j, T j → j < h.length)
    (hP : ∀ s : St, s.heap = h ++ [.hash [] .nil 0, .arr []] → P s)
    (hpack : ChunkStopsETX B X (fun j => W0 j ∨ j = h.length ∨ j = h.length + 1) T
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.hash [] .nil 0, .arr []]) n R)
    (Y : Blk) (st : St) (J : Nat → List (Value × Value) → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i Z s (e : Env), J i Z s → J i Z { s with env := e })
    (hJT : ∀ i Z s (H : Heap), J i Z s → HeapUpd T s.heap H → J i Z { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJs : ∀ i Z s j o, J i Z s → (j = h.length ∨ j = h.length + 1) → J i Z { s with heap := s.heap.set j o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) Z s v, J i Z s → HeapUpd (fun j => W0 j ∨ T j) h s.heap → R i s.heap v →
      (∃ key s', Y [v] s = (.ok key, s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ hashKeyLike key = true ∧
        (isNaNKey key = true → ∀ z ∈ Z, isNaNKey z.2 = false) ∧ J (i + 1) (Z ++ [(v, key)]) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', Y [v] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#uniq") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ Z : List (Value × Value), r = .ok (.ref "Array" (h.length + 1)) ∧ s'.env = st.env ∧ Z.length = n ∧
          arrGet s'.heap (h.length + 1) = some ((uniqByL (keyNorm ∘ Prod.snd) Z).map Prod.fst) ∧
          HeapUpd W0 h s'.heap ∧ J n Z s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s' ∧ (X → HeapUpd W0 h s'.heap)) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧ (B → HeapUpd W0 h s'.heap))) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hJh : ∀ i Z s (t : Heap), J i Z s → J i Z { s with heap := s.heap ++ t } :=
    fun i Z s t hJ => hJT i Z s _ hJ (HeapUpd.append _ _ _)
  have hv := hvo.denote_eq
  subst hst
  have hv' : ∀ call body c' E out fr, curRef E = some a → denote call (enumrValsE body) c' ⟨E, out, st.heap, fr⟩ =
      denote call body c' ⟨E, out, st.heap, fr⟩ :=
    fun call body c' E out fr hE => hv _ _ _ _ hE rfl
  have hpr : (enumrValsE (enumUniqE.eachTo "%each_pack")).hasProcRet = false := by decide
  rw [enumUniqE_eq] at hpr
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrUniq]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [enumUniqE_eq, Methods.find?, withHomeO, catchRetO, hpr]
  simp [enumFoldE, enumEachE, Expr.eachTo, denote, rubym, Env.set, selfKey, blockMarker, List.lookup, hv',
    curRef, ctorKey, selfVal, evalSelf, liftE, denoteArgs_nil, denoteArgs_cons, Env.lookup, bindO, hashLit, hashLitO,
    hashLitKeysOk, hashPairs, arrLit, allocO, enumS, enumR, hashKeyLike, hashKeyOk, isNaNKey]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO [enumX] [enumX, enumY, cmpVar] _ = YB
  let L := st.heap.length
  let U : List (Value × Value) → List (Value × Value) := fun Z => uniqByL (keyNorm ∘ Prod.snd) Z
  let J' : Nat → St → Prop := fun i s => ∃ E F Z, s.frames = E :: F ∧ Z.length = i ∧
    UniqInv L (U Z) { env := E, out := s.out, heap := s.heap, frames := F } ∧ HeapUpd (fun j => W0 j ∨ T j) st.heap s.heap ∧
    J i Z { env := E, out := s.out, heap := s.heap, frames := F }
  let E0 : Env := [("%r", Value.ref "Array" (L + 1)), ("%s", Value.ref "Hash" L), ("%block", Value.bool true),
    ("self", Value.ref "Enumerator" a)]
  let S0 : St := { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0, .arr []], frames := E0 :: st.frames }
  have hJ'0 : J' 0 S0 := by
    refine ⟨E0, st.frames, [], rfl, rfl, ⟨by simp [S0, U, uniqByL, uniqByAcc, L], by simp [S0, U, uniqByL, uniqByAcc, L],
      rfl, rfl, rfl, rfl, rfl, rfl⟩, HeapUpd.append _ _ _, ?_⟩
    have := hJe _ _ _ E0 (hJh _ _ _ [.hash [] .nil 0, .arr []] hJ0)
    simpa [S0] using this
  have hJ'e : ∀ i s (e : Env), J' i s → J' i { s with env := e } := fun i s e h => h
  have hTL : ∀ j, T j → j < L := fun j hj => hT j hj
  have hJ'T : ∀ i s (H : Heap), J' i s → HeapUpd T s.heap H → J' i { s with heap := H } := by
    intro i s H ⟨E, F, Z, hF, hZ, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, hu, hJ⟩ hH
    refine ⟨E, F, Z, hF, hZ, ⟨?_, ?_, h2, h3, h4, h5, h6, h7⟩, hu.trans (hH.mono fun _ h => .inr h), hJT _ _ _ H hJ hH⟩
    · exact hH.getElem? (fun h => by have := hTL _ h; omega) h0
    · exact hH.getElem? (fun h => by have := hTL _ h; omega) h1
  let Q' : Error → St → Prop := fun e s => (∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∧
    ((∃ cl msg rv, e = .exc cl msg rv) ∨ ∃ d w, e = .brkOut d w ∧ d < st.frames.length)
  have hQ'T : ∀ e s (H : Heap), Q' e s → HeapUpd T s.heap H → H.length = s.heap.length → Q' e { s with heap := H } :=
    fun e s H ⟨hQ, he⟩ hu hl => ⟨fun E => hQT _ _ H (hQ E) hu hl, he⟩
  let WQ : Nat → Prop := fun j => W0 j ∨ j = st.heap.length ∨ j = st.heap.length + 1
  have hstep : ∀ i (_ : i < n) s v, J' i s → HeapUpd (fun j => WQ j ∨ T j) (st.heap ++ [.hash [] .nil 0, .arr []]) s.heap →
      R i s.heap v →
      (∃ v' s', YB [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd WQ s.heap s'.heap ∧ J' (i + 1) s') ∨
      (∃ d w s', YB [v] s = (.error (.brkOut d w), s') ∧ d < S0.frames.length ∧ (B → HeapUpd WQ s.heap s'.heap) ∧
        ∀ E : Env, Q' (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', YB [v] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd WQ s.heap s'.heap) ∧
        ∀ E : Env, Q' (.exc cl msg rv) { s' with env := E }) := by
    intro i hi s v ⟨E, F, Z, hF, hZ, hI, hu, hJs'⟩ _ hR
    have hJ1 : J i Z { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs'
    rcases hY i hi Z _ v hJ1 hu hR with ⟨key, s1, hY1, he1, hu1, hk, hnan, hJ2⟩ | ⟨d, w, s1, hY1, hd, hB2, hQ⟩ |
      ⟨cl, msg, rv, s1, hY1, hX2, hQ⟩
    · left
      have hsl : L ≤ s.heap.length := hu.1
      have hu0 : HeapUpd W0 (s.heap.take L) s.heap :=
        ⟨by simp; omega, fun j hj _ => by
          have hjL : j < L := by simp at hj; omega
          simp [hjL]⟩
      have hl0 : (s.heap.take L).length = L := by simp; omega
      obtain ⟨v', s2, hrun, hI2, -, huQ, hJ3⟩ := uniq_one_step (call := table ms (k + 4))
        (c := { mode := c.mode, fuel := c.fuel, blk := some Y }) rfl (W := W0) (H0 := s.heap.take L) (L := L)
        (by omega) (fun j hj => by rw [hl0]; exact hW0 j hj)
        (J (i + 1) (Z ++ [(v, key)])) (hJe _ _) (hJs _ _) hI hu0 (uniq_hin_two hk hnan) hY1 he1 hu1 hJ2
      refine ⟨v', { s2 with env := s.env, frames := s2.env :: s2.frames }, ?_, rfl, ?_, s2.env, s2.frames,
        Z ++ [(v, key)], rfl, by simp [hZ], ?_,
        hu.trans_ge huQ (fun j hj => hj.elim (fun hj => .inl (.inl hj))
          (fun hj => .inr (hj.elim (fun h => Nat.le_of_eq h.symm) (fun h => by omega)))), hJ3⟩
      · subst hYB; exact yieldBlkO_of_blockO hF hrun
      · exact huQ
      · simpa [U, uniqByL_snoc, uniqStep] using hI2
    · right; left
      obtain ⟨-, -, -, -, hm, -, -, -⟩ := hI
      have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      refine ⟨d, w, { s1 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s1.env :: s1.frames }, ?_,
        by simp [S0]; omega, fun hb => (hB2 hb).mono fun _ h => .inl h,
        fun E' => ⟨fun E'' => by simpa using hQ E'', .inr ⟨d, w, rfl, hd⟩⟩⟩
      subst hYB
      rw [yieldBlkO_cons hF]
      simp [uniqBodyE, enumPushE, bindParams, yieldArgs_one, rubym, enumX, enumY, enumS, enumR, cmpVar,
        denoteArgs_cons, denoteArgs_nil, denote, var, blockGivenM_run, hm1, env_lookup_eq, lookup_set_self, yieldM, yieldO]
      simp [bindO, hY1, handleO, excO]
    · right; right
      obtain ⟨-, -, -, -, hm, -, -, -⟩ := hI
      have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      refine ⟨cl, msg, rv, { s1 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s1.env :: s1.frames }, ?_,
        fun hx => (hX2 hx).mono fun _ h => .inl h, fun E' => ⟨fun E'' => by simpa using hQ E'', .inl ⟨cl, msg, rv, rfl⟩⟩⟩
      subst hYB
      rw [yieldBlkO_cons hF]
      simp [uniqBodyE, enumPushE, bindParams, yieldArgs_one, rubym, enumX, enumY, enumS, enumR, cmpVar,
        denoteArgs_cons, denoteArgs_nil, denote, var, blockGivenM_run, hm1, env_lookup_eq, lookup_set_self, yieldM, yieldO]
      simp [bindO, hY1, handleO, excO]
  obtain ⟨r, s', hrun, hcase⟩ := hpack YB S0 J' Q' (hP _ rfl) (HeapUpd.refl _ _) hJ'e hJ'T hQ'T hJ'0 hstep
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  rcases hcase with ⟨v', rfl, he', hu, E, F, Z, hF, hZ, hI, hu', hJn⟩ | ⟨e, rfl, ⟨hQ, he⟩, hB, hX⟩
  · have hcb := callBlockO_ok (st := St.mk E0 st.out (st.heap ++ [.hash [] .nil 0, .arr []]) st.frames) hrun hF
    erw [hcb]
    obtain ⟨-, hL1, hr, -⟩ := hI
    simp only [hr]
    refine ⟨_, _, rfl, .inl ⟨rfl, rfl, Z, hZ, ?_, (HeapUpd.append W0 st.heap _).trans_ge hu (fun j hj => hj.elim .inl
      (fun hj => .inr (hj.elim (fun h => Nat.le_of_eq h.symm) (fun h => by omega)))), ?_⟩⟩
    · simp [arrGet, hL1, U, L]
    · have := hJe _ _ _ st.env hJn
      simpa using this
  · rcases he with ⟨cl, msg, rv, rfl⟩ | ⟨d, w, rfl, hd⟩
    · have hcb := callBlockO_exc (st := St.mk E0 st.out (st.heap ++ [.hash [] .nil 0, .arr []]) st.frames) hrun
      erw [hcb]
      simp only [excFix_exc]
      refine ⟨_, _, rfl, .inr (.inl ⟨cl, msg, rv, rfl, ?_, fun hx => ?_⟩)⟩
      · simpa [popFrameSt] using hQ (s'.frames.headD E0)
      · exact (HeapUpd.append W0 st.heap _).trans_ge (hX hx cl msg rv rfl) (fun j hj => hj.elim .inl
          (fun hj => .inr (hj.elim (fun h => Nat.le_of_eq h.symm) (fun h => by omega))))
    · have hcb := callBlockO_brkOut_ne (st := St.mk E0 st.out (st.heap ++ [.hash [] .nil 0, .arr []]) st.frames) hrun
        (Nat.ne_of_lt hd)
      erw [hcb]
      refine ⟨_, _, rfl, .inr (.inr ⟨d, w, rfl, hd, ?_, fun hb => ?_⟩)⟩
      · simpa [popFrameSt] using hQ (s'.frames.headD E0)
      · exact (HeapUpd.append W0 st.heap _).trans_ge (hB hb d w rfl) (fun j hj => hj.elim .inl
          (fun hj => .inr (hj.elim (fun h => Nat.le_of_eq h.symm) (fun h => by omega))))

/-- **値を1つ渡す Enumerator の `uniq { ... }` の一般の仕様**: 番地 `a` の Enumerator が受けた値をそのまま渡すメソッドを覚えていて
（`ValsOther`）、`%each_pack` が、ブロックが番地 `W0` と `uniq` が作る作業用の Hash・結果の配列（番地 `h.length`・`h.length + 1`）を
書き換えてよく、`break` か例外で抜けてよい形で `n` 個の値を順に渡すとする（`ChunkStopsE`）。`i` 回目のブロックは、受けた値 `v` について
Hash のキーにできる種類の値 `key` を返して（NaN なら、それまでのキーに NaN がない）不変条件 `J i Z`（`Z` はそれまでの「値とキー」の組の列）
を `J (i + 1) (Z ++ [(v, key)])` に進めるか、例外で抜けて `Q` を満たすとする。このとき `uniq { ... }` は、ブロックがどれも値を返せば、
キーがはじめて出た位置の値だけを残した列 `(uniqByL (keyNorm ∘ Prod.snd) Z).map Prod.fst` の新しい配列（番地 `h.length + 1`）を返して
`J n Z`、例外で抜ければ同じ例外で止まって `Q` を満たす。`enumr_uniq_TX` の `T`・`B`・`X` が空の系。 -/
theorem enumr_uniq_one {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#uniq&") (hvo : ValsOther h a) (hW0 : ∀ j, W0 j → j < h.length)
    (hP : ∀ s : St, s.heap = h ++ [.hash [] .nil 0, .arr []] → P s)
    (hpack : ChunkStopsE (fun j => W0 j ∨ j = h.length ∨ j = h.length + 1)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.hash [] .nil 0, .arr []]) n R)
    (Y : Blk) (st : St) (J : Nat → List (Value × Value) → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i Z s (e : Env), J i Z s → J i Z { s with env := e })
    (hJh : ∀ i Z s (t : Heap), J i Z s → J i Z { s with heap := s.heap ++ t })
    (hJs : ∀ i Z s j o, J i Z s → (j = h.length ∨ j = h.length + 1) → J i Z { s with heap := s.heap.set j o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) Z s v, J i Z s → HeapUpd W0 h s.heap → R i s.heap v →
      (∃ key s', Y [v] s = (.ok key, s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ hashKeyLike key = true ∧
        (isNaNKey key = true → ∀ z ∈ Z, isNaNKey z.2 = false) ∧ J (i + 1) (Z ++ [(v, key)]) s') ∨
      (∃ cl msg rv s', Y [v] s = (.error (.exc cl msg rv), s') ∧ ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#uniq") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ Z : List (Value × Value), r = .ok (.ref "Array" (h.length + 1)) ∧ s'.env = st.env ∧ Z.length = n ∧
          arrGet s'.heap (h.length + 1) = some ((uniqByL (keyNorm ∘ Prod.snd) Z).map Prod.fst) ∧
          HeapUpd W0 h s'.heap ∧ J n Z s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s')) := by
  obtain ⟨r, s', hrun, hc⟩ := enumr_uniq_TX (B := False) (X := False) (T := fun _ => False)
    (Q := fun e s => (∃ cl m rv, e = .exc cl m rv) ∧ Q e s) hms hvo hW0 (fun _ h => h.elim) hP
    (chunkStopsETX_of_B (chunkStopsETB_of_ET (chunkStopsET_of_E hpack))) Y st J hst hJe
    (fun i Z s H hJ hu => by obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu; exact hJh i Z s t hJ)
    (fun e s H hQ hu hl => by
      obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu
      obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      simpa using hQ) hJs hJ0
    (fun i hi Z s v hJ hu hR => (hY i hi Z s v hJ (hu.mono fun _ h => h.elim id False.elim) hR).imp id
      (fun ⟨cl, msg, rv, s', h1, hQ⟩ => .inr ⟨cl, msg, rv, s', h1, False.elim, fun E => ⟨⟨cl, msg, rv, rfl⟩, hQ E⟩⟩))
  refine ⟨r, s', hrun, ?_⟩
  rcases hc with hc | ⟨cl, msg, rv, h1, ⟨_, hQ⟩, _⟩ | ⟨d, w, _, _, ⟨⟨_, _, _, he⟩, _⟩, _⟩
  · exact .inl hc
  · exact .inr ⟨cl, msg, rv, h1, hQ⟩
  · cases he

end SpinelSem
