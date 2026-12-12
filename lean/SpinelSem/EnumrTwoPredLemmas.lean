import SpinelSem.MapExcLemmas
import SpinelSem.TmpWriteReadProtocol

/-!
# 値を2つ渡す Enumerator の `any?`・`all?`・`none?`

docs/decisions/2026-12-08-enumerator-two-specs.md。`each_with_index`・`with_index`・`each_with_object` を覚えた Enumerator
（`ValsTwo`）の `any?`・`all?`・`none?` は、`%each_pack` がまとめた2要素の配列 `[x, y]` を分けて `yield(x, y)` でブロックに渡す。
3つの本体は同じ形（`%r` を初めの値 `b0` にし、ブロックの値の truthy が `stopT` になったら `%r` を `!b0` にして `break`）なので、
その形の一般の仕様 `enumr_pred_two` から3つを出す（`any?` は `b0 = false`・`stopT = true`、`all?` は `true`・`false`、
`none?` は `true`・`true`）。

- `enumr_pred_twoTB`: `%each_pack` が回しているあいだだけ番地 `TW` を書き換えてよい形（`ChunkStopsETB`。Hash の `each_with_object` の
  Enumerator。docs/decisions/2026-12-09-hash-ewo-map-pred.md）。`break` で抜けたあとも `TW` が戻るなら、途中で止まったときのヒープも
  `W0` だけの書き換え（docs/decisions/2026-12-09-tmp-write-break-restore.md）
- `enumr_pred_twoTXB`: 例外で抜けたあとも `TW` が戻る形（`ChunkStopsETX`。docs/decisions/2026-12-09-pred-exc-restore.md）で、
  利用者のブロックが `break` で抜けてもよい（docs/decisions/2026-12-10-two-value-pred-break.md）。`enumr_pred_twoTX` はブロックが
  `break` で抜けない系、`enumr_pred_twoTB` はさらに `X` が偽の系
- `enumr_pred_twoTXBS`: `enumr_pred_twoTXB` を、ブロックが受け手の Hash の値を書き換えてよい約束（`ChunkStopsETXS`。
  docs/decisions/2026-12-11-hash-ewo-pred-rewrite.md）に広げた形。`enumr_pred_twoTXB` はその系
- `enumr_pred_twoTXBSG`: さらに読む組を呼ぶ側の不変条件が決める約束（`ChunkStopsETXSG`。docs/decisions/2026-12-11-hash-wi-rewrite.md）に
  広げた形。`enumr_pred_twoTXBS` はその系
- `enumr_pred_twoT`: その `B` が偽の形（`ChunkStopsET`）
- `enumr_pred_two`: その `TW` が空の形（`ChunkStopsE`）
-/

namespace SpinelSem

/-- `any?`・`all?`・`none?` の、ブロックの値で止める本体: 条件の truthy が `stopT` なら `%r` を `!b0` にして `break`。 -/
def predStopE (b0 stopT : Bool) : Expr :=
  if stopT then .ite enumCondE (.seq (.assign enumR (.bool !b0)) (.brk .nil)) .nil
  else .ite enumCondE .nil (.seq (.assign enumR (.bool !b0)) (.brk .nil))

/-- Enumerator の `any?`・`all?`・`none?` の本体（`each` を `%each_pack` にしたもの）。 -/
def enumrPredBody (f : String) (b0 stopT : Bool) : Expr :=
  (enumPredM "Enumerator" f (.bool b0) (predStopE b0 stopT)).body.eachTo "%each_pack"

theorem builtinEnumTarget_enumrAny :
    builtinEnumTarget? "Enumerator#any?&" =
      some (enumMethod "Enumerator" "any?" [cmpA] [enumOptU] (enumrValsE (enumrPredBody "any?" false true)), true) := by
  with_unfolding_all rfl

theorem builtinEnumTarget_enumrAll :
    builtinEnumTarget? "Enumerator#all?&" =
      some (enumMethod "Enumerator" "all?" [cmpA] [enumOptU] (enumrValsE (enumrPredBody "all?" true false)), true) := by
  with_unfolding_all rfl

theorem builtinEnumTarget_enumrNone :
    builtinEnumTarget? "Enumerator#none?&" =
      some (enumMethod "Enumerator" "none?" [cmpA] [enumOptU] (enumrValsE (enumrPredBody "none?" true true)), true) := by
  with_unfolding_all rfl

/-- **値を2つ渡す Enumerator の `any?`・`all?`・`none?` の一般の仕様**: 番地 `a` の Enumerator が値を2つ渡すメソッドを覚えていて
（`ValsTwo`）、`%each_pack` が `n` 個の値（どれも2要素の配列。`hR2`）を `ChunkStopsE` の形で順に渡すとする。`g` は本体が
`enumrPredBody f b0 stopT` のメソッド（`builtinEnumTarget_enumrAny`・`_enumrAll`・`_enumrNone`）。メソッドは2要素の配列を分けて
`yield(x0, x1)` でブロック `Y` に渡す。`i` 回目のブロックは値 `v'` を返し、`v'` の truthy が `stopT` なら止まったときの性質 `T` を、
そうでなければ不変条件 `J (i + 1)` を満たすか、例外で抜けて `Q` を満たすとする。ブロックは `frames` の長さを変えない。
このとき、最後まで回れば `b0` を返して `J n`、途中で止まれば `!b0` を返して `T`、例外で抜ければ同じ例外で止まって `Q` を満たす。
`%each_pack` は回しているあいだだけ番地 `TW` を書き換えてよく（`ChunkStopsET`。Hash の `each_with_object` の Enumerator）、`J` は
`TW` の書き換えで、`T`・`Q` は長さを変えない `TW` の書き換えで崩れないこと。途中で止まったときのヒープは、`h` から `W0` と `TW` の
番地を書き換えたもの。`%each_pack` が `break` で抜けたあとも `TW` を戻すなら（`ChunkStopsETB` の `B`）、`h` から `W0` だけを書き換えた
もの（docs/decisions/2026-12-09-tmp-write-break-restore.md）。例外で抜けたあとも `TW` を戻すなら（`ChunkStopsETX` の `X`）、例外で
止まったときのヒープも `h` から `W0` だけを書き換えたもの（docs/decisions/2026-12-09-pred-exc-restore.md）。
利用者のブロック `Y` は `break`（`d` は呼び出し元より外の深さ）で抜けてもよく、そのときメソッドも同じ `break` で止まって `Q` を満たし、
`B` なら止まったときのヒープは `h` から `W0` だけを書き換えたもの（docs/decisions/2026-12-10-two-value-pred-break.md）。
`enumr_pred_twoTX` は `Y` が `break` で抜けない系。
`J` が成り立つ状態のヒープで `G` が成り立つとき、読む組を呼ぶ側が決める約束（`ChunkStopsETXSG`。docs/decisions/2026-12-11-hash-wi-rewrite.md）に広げた形。 -/
theorem enumr_pred_twoTXBSG {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 TW : Nat → Prop} {SR TR : Heap → Heap → Prop} {G : Nat → Heap → Prop} {P : St → Prop} {g f : String} {b0 stopT : Bool}
    (htgt : builtinEnumTarget? g =
      some (enumMethod "Enumerator" f [cmpA] [enumOptU] (enumrValsE (enumrPredBody f b0 stopT)), true))
    (hg : g ≠ procCallName) (hms : NoDef ms g) (hvt : ValsTwo h a) (hP : ∀ s : St, s.heap = h → P s)
    (hSR0 : SR h h) (hpack : ChunkStopsETXSG B X W0 TW SR TR G
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (Y : Blk) (st : St) (J : Nat → St → Prop) (T : St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJT : ∀ i s (H : Heap), J i s → HeapUpd TW s.heap H → TR s.heap H → J i { s with heap := H })
    (hTe : ∀ s (e : Env), T s → T { s with env := e })
    (hTT : ∀ s (H : Heap), T s → HeapUpd TW s.heap H → TR s.heap H → H.length = s.heap.length → T { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd TW s.heap H → TR s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hG : ∀ i s, J i s → G i s.heap)
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s p x0 x1, J i s → HeapUpd (fun j => W0 j ∨ TW j) h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ v' s', Y [x0, x1] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap ∧ (v'.truthy = stopT → T s') ∧ (v'.truthy ≠ stopT → J (i + 1) s')) ∨
      (∃ d w s', Y [x0, x1] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) g [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((r = .ok (.bool b0) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ SR h s'.heap ∧ J n s') ∨
        (r = .ok (.bool !b0) ∧ s'.env = st.env ∧ HeapUpd (fun j => W0 j ∨ TW j) h s'.heap ∧
          (B → HeapUpd W0 h s'.heap ∧ SR h s'.heap) ∧ T s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s' ∧ (X → HeapUpd W0 h s'.heap ∧ SR h s'.heap)) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧
          (B → HeapUpd W0 h s'.heap ∧ SR h s'.heap))) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hv := hvt.denote_eq
  subst hst
  have hv' : ∀ call body c' E out fr, curRef E = some a → denote call (enumrValsE body) c' ⟨E, out, st.heap, fr⟩ =
      denote call body.splitYield c' ⟨E, out, st.heap, fr⟩ :=
    fun call body c' E out fr hE => hv _ _ _ _ hE rfl
  have hpr : (enumrValsE (enumrPredBody f b0 stopT)).hasProcRet = false := by
    cases b0 <;> cases stopT <;> rfl
  rw [table_succ]
  simp [invokeO, h1, h2, h3, hg, htgt]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [Methods.find?, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, defaultsPrefix, Expr.hasProcRet, hpr]
  cases stopT <;>
  simp [enumrPredBody, enumPredM, enumPatCallE, predStopE, enumMethod, enumFoldE, enumEachE, enumCondE, outOfModelE, enumOptU, Expr.eachTo,
    denote, rubym, Env.set, selfKey, blockMarker, List.lookup, cmpA, enumU, hv', curRef, ctorKey, Expr.splitYield, enumX,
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
      obtain ⟨p, x0, x1, rfl, hp⟩ := hR2 _ _ _ hR
      have hJ1 : J i { env := E.set "%x" (.ref "Array" p), out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      have hm1 : List.lookup blockMarker (E.set "%x" (.ref "Array" p)) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      rcases hY i hi _ p x0 x1 hJ1 hus hR hp with ⟨v', s2, hY2, he2, hfl2, hu2, hsr2, hT2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hB2, hQ⟩ |
        ⟨cl, msg, rv, s2, hY2, hX2, hQ⟩
      · simp at he2 hfl2
        by_cases hs : v'.truthy = false
        · -- 止める: `%r` を `!b0` にして `break`
          right; left
          refine ⟨F.length, .nil, St.mk s.env s2.out s2.heap
            (restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" (.ref "Array" p)).set "%r" (.bool !b0)) :: s2.frames),
            ?_, by simp [S0, E1, hFl], fun _ => ⟨hu2, hsr2⟩, fun E' => .inr (.inl ⟨by rw [hFl], _, s2.frames, rfl, ?_, hus.trans (hu2.mono fun _ h => .inl h), ?_⟩)⟩
          · subst hYB
            rw [yieldBlkO_cons hF]
            simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
              blockGivenM_run, hm1, arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1),
              hp, yieldM, yieldO, hY2, dispatch_array, he2, hs, breakM, RubyM.throw]
          · simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]; simp [lookup_set_self]
          · have := hTe _ E' (hT2 hs)
            simpa using this
        · have hs' : v'.truthy = !false := by revert hs; cases v'.truthy <;> simp
          left
          refine ⟨.nil, St.mk s.env s2.out s2.heap
            (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" (.ref "Array" p)) :: s2.frames), ?_, rfl, hu2, hsr2, ?_⟩
          · subst hYB
            rw [yieldBlkO_cons hF]
            simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
              blockGivenM_run, hm1, arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1),
              hp, yieldM, yieldO, hY2, dispatch_array, he2, hs']
          · refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" (.ref "Array" p)), s2.frames, rfl, by rw [hfl2, hFl],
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
          blockGivenM_run, hm1, arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1),
          hp, yieldM, yieldO, hY2, dispatch_array]
      · right; right
        refine ⟨cl, msg, rv, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
          hX2, fun E' => .inl ⟨cl, msg, rv, rfl, fun E'' => by simpa using hQ E''⟩⟩
        subst hYB
        rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
          blockGivenM_run, hm1, arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1),
          hp, yieldM, yieldO, hY2, dispatch_array]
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
      obtain ⟨p, x0, x1, rfl, hp⟩ := hR2 _ _ _ hR
      have hJ1 : J i { env := E.set "%x" (.ref "Array" p), out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      have hm1 : List.lookup blockMarker (E.set "%x" (.ref "Array" p)) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      rcases hY i hi _ p x0 x1 hJ1 hus hR hp with ⟨v', s2, hY2, he2, hfl2, hu2, hsr2, hT2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hB2, hQ⟩ |
        ⟨cl, msg, rv, s2, hY2, hX2, hQ⟩
      · simp at he2 hfl2
        by_cases hs : v'.truthy = true
        · -- 止める: `%r` を `!b0` にして `break`
          right; left
          refine ⟨F.length, .nil, St.mk s.env s2.out s2.heap
            (restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" (.ref "Array" p)).set "%r" (.bool !b0)) :: s2.frames),
            ?_, by simp [S0, E1, hFl], fun _ => ⟨hu2, hsr2⟩, fun E' => .inr (.inl ⟨by rw [hFl], _, s2.frames, rfl, ?_, hus.trans (hu2.mono fun _ h => .inl h), ?_⟩)⟩
          · subst hYB
            rw [yieldBlkO_cons hF]
            simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
              blockGivenM_run, hm1, arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1),
              hp, yieldM, yieldO, hY2, dispatch_array, he2, hs, breakM, RubyM.throw]
          · simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]; simp [lookup_set_self]
          · have := hTe _ E' (hT2 hs)
            simpa using this
        · have hs' : v'.truthy = !true := by revert hs; cases v'.truthy <;> simp
          left
          refine ⟨.nil, St.mk s.env s2.out s2.heap
            (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" (.ref "Array" p)) :: s2.frames), ?_, rfl, hu2, hsr2, ?_⟩
          · subst hYB
            rw [yieldBlkO_cons hF]
            simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
              blockGivenM_run, hm1, arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1),
              hp, yieldM, yieldO, hY2, dispatch_array, he2, hs']
          · refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" (.ref "Array" p)), s2.frames, rfl, by rw [hfl2, hFl],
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
          blockGivenM_run, hm1, arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1),
          hp, yieldM, yieldO, hY2, dispatch_array]
      · right; right
        refine ⟨cl, msg, rv, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
          hX2, fun E' => .inl ⟨cl, msg, rv, rfl, fun E'' => by simpa using hQ E''⟩⟩
        subst hYB
        rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
          blockGivenM_run, hm1, arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1),
          hp, yieldM, yieldO, hY2, dispatch_array]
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

/-- **値を2つ渡す Enumerator の `any?`・`all?`・`none?` の一般の仕様**: 番地 `a` の Enumerator が値を2つ渡すメソッドを覚えていて
（`ValsTwo`）、`%each_pack` が `n` 個の値（どれも2要素の配列。`hR2`）を `ChunkStopsE` の形で順に渡すとする。`g` は本体が
`enumrPredBody f b0 stopT` のメソッド（`builtinEnumTarget_enumrAny`・`_enumrAll`・`_enumrNone`）。メソッドは2要素の配列を分けて
`yield(x0, x1)` でブロック `Y` に渡す。`i` 回目のブロックは値 `v'` を返し、`v'` の truthy が `stopT` なら止まったときの性質 `T` を、
そうでなければ不変条件 `J (i + 1)` を満たすか、例外で抜けて `Q` を満たすとする。ブロックは `frames` の長さを変えない。
このとき、最後まで回れば `b0` を返して `J n`、途中で止まれば `!b0` を返して `T`、例外で抜ければ同じ例外で止まって `Q` を満たす。
`%each_pack` は回しているあいだだけ番地 `TW` を書き換えてよく（`ChunkStopsET`。Hash の `each_with_object` の Enumerator）、`J` は
`TW` の書き換えで、`T`・`Q` は長さを変えない `TW` の書き換えで崩れないこと。途中で止まったときのヒープは、`h` から `W0` と `TW` の
番地を書き換えたもの。`%each_pack` が `break` で抜けたあとも `TW` を戻すなら（`ChunkStopsETB` の `B`）、`h` から `W0` だけを書き換えた
もの（docs/decisions/2026-12-09-tmp-write-break-restore.md）。例外で抜けたあとも `TW` を戻すなら（`ChunkStopsETX` の `X`）、例外で
止まったときのヒープも `h` から `W0` だけを書き換えたもの（docs/decisions/2026-12-09-pred-exc-restore.md）。
利用者のブロック `Y` は `break`（`d` は呼び出し元より外の深さ）で抜けてもよく、そのときメソッドも同じ `break` で止まって `Q` を満たし、
`B` なら止まったときのヒープは `h` から `W0` だけを書き換えたもの（docs/decisions/2026-12-10-two-value-pred-break.md）。
`enumr_pred_twoTX` は `Y` が `break` で抜けない系。
`enumr_pred_twoTXBSG` の `G` が自明な系。 -/
theorem enumr_pred_twoTXBS {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 TW : Nat → Prop} {SR TR : Heap → Heap → Prop} {P : St → Prop} {g f : String} {b0 stopT : Bool}
    (htgt : builtinEnumTarget? g =
      some (enumMethod "Enumerator" f [cmpA] [enumOptU] (enumrValsE (enumrPredBody f b0 stopT)), true))
    (hg : g ≠ procCallName) (hms : NoDef ms g) (hvt : ValsTwo h a) (hP : ∀ s : St, s.heap = h → P s)
    (hSR0 : SR h h) (hpack : ChunkStopsETXS B X W0 TW SR TR
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (Y : Blk) (st : St) (J : Nat → St → Prop) (T : St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJT : ∀ i s (H : Heap), J i s → HeapUpd TW s.heap H → TR s.heap H → J i { s with heap := H })
    (hTe : ∀ s (e : Env), T s → T { s with env := e })
    (hTT : ∀ s (H : Heap), T s → HeapUpd TW s.heap H → TR s.heap H → H.length = s.heap.length → T { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd TW s.heap H → TR s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s p x0 x1, J i s → HeapUpd (fun j => W0 j ∨ TW j) h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ v' s', Y [x0, x1] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap ∧ (v'.truthy = stopT → T s') ∧ (v'.truthy ≠ stopT → J (i + 1) s')) ∨
      (∃ d w s', Y [x0, x1] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) g [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((r = .ok (.bool b0) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ SR h s'.heap ∧ J n s') ∨
        (r = .ok (.bool !b0) ∧ s'.env = st.env ∧ HeapUpd (fun j => W0 j ∨ TW j) h s'.heap ∧
          (B → HeapUpd W0 h s'.heap ∧ SR h s'.heap) ∧ T s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s' ∧ (X → HeapUpd W0 h s'.heap ∧ SR h s'.heap)) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧
          (B → HeapUpd W0 h s'.heap ∧ SR h s'.heap))) :=
  enumr_pred_twoTXBSG (G := fun _ _ => True) htgt hg hms hvt hP hSR0 (chunkStopsETXSG_of_ETXS hpack) hR2 Y st J T Q hst hJe hJT hTe hTT hQT (fun _ _ _ => trivial) hJ0 hY

/-- **`enumr_pred_twoTXBS` の、ブロックと呼び出しが保つ関係 `SR` と、`J`・`T`・`Q` が崩れなくてよい書き換えを絞る関係 `TR` が
自明な形**（`ChunkStopsETX`。`chunkStopsETXS_of_ETX`）。 -/
theorem enumr_pred_twoTXB {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 TW : Nat → Prop} {P : St → Prop} {g f : String} {b0 stopT : Bool}
    (htgt : builtinEnumTarget? g =
      some (enumMethod "Enumerator" f [cmpA] [enumOptU] (enumrValsE (enumrPredBody f b0 stopT)), true))
    (hg : g ≠ procCallName) (hms : NoDef ms g) (hvt : ValsTwo h a) (hP : ∀ s : St, s.heap = h → P s)
    (hpack : ChunkStopsETX B X W0 TW
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (Y : Blk) (st : St) (J : Nat → St → Prop) (T : St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJT : ∀ i s (H : Heap), J i s → HeapUpd TW s.heap H → J i { s with heap := H })
    (hTe : ∀ s (e : Env), T s → T { s with env := e })
    (hTT : ∀ s (H : Heap), T s → HeapUpd TW s.heap H → H.length = s.heap.length → T { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd TW s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s p x0 x1, J i s → HeapUpd (fun j => W0 j ∨ TW j) h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ v' s', Y [x0, x1] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        HeapUpd W0 s.heap s'.heap ∧ (v'.truthy = stopT → T s') ∧ (v'.truthy ≠ stopT → J (i + 1) s')) ∨
      (∃ d w s', Y [x0, x1] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) g [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((r = .ok (.bool b0) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ J n s') ∨
        (r = .ok (.bool !b0) ∧ s'.env = st.env ∧ HeapUpd (fun j => W0 j ∨ TW j) h s'.heap ∧ (B → HeapUpd W0 h s'.heap) ∧ T s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s' ∧ (X → HeapUpd W0 h s'.heap)) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧ (B → HeapUpd W0 h s'.heap))) := by
  obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXBS (SR := fun _ _ => True) (TR := fun _ _ => True) htgt hg hms hvt hP trivial
    (chunkStopsETXS_of_ETX hpack) hR2 Y st J T Q hst hJe (fun i s H hJ hu _ => hJT i s H hJ hu) hTe
    (fun s H hT hu _ hl => hTT s H hT hu hl) (fun e s H hQ hu _ hl => hQT e s H hQ hu hl) hJ0
    (fun i hi s p x0 x1 hJ hu hR hp => (hY i hi s p x0 x1 hJ hu hR hp).imp
      (fun ⟨v', s', a1, a2, a3, a4, a5, a6⟩ => ⟨v', s', a1, a2, a3, a4, trivial, a5, a6⟩)
      (Or.imp (fun ⟨d, w, s', a1, a2, a3, a4⟩ => ⟨d, w, s', a1, a2, fun hb => ⟨a3 hb, trivial⟩, a4⟩)
        (fun ⟨cl, msg, rv, s', a1, a2, a3⟩ => ⟨cl, msg, rv, s', a1, fun hx => ⟨a2 hx, trivial⟩, a3⟩)))
  refine ⟨r, s', hrun, ?_⟩
  rcases hcase with ⟨a1, a2, a3, -, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨cl, msg, rv, a1, a2, a3⟩ | ⟨d, w, a1, a2, a3, a4⟩
  · exact .inl ⟨a1, a2, a3, a5⟩
  · exact .inr (.inl ⟨a1, a2, a3, fun hb => (a4 hb).1, a5⟩)
  · exact .inr (.inr (.inl ⟨cl, msg, rv, a1, a2, fun hx => (a3 hx).1⟩))
  · exact .inr (.inr (.inr ⟨d, w, a1, a2, a3, fun hb => (a4 hb).1⟩))

/-- **値を2つ渡す Enumerator の `any?`・`all?`・`none?` の一般の仕様（利用者のブロックが `break` で抜けない形）**:
`enumr_pred_twoTXB` の系。`Q` を「例外で、かつ `Q`」に絞って重ねると、`break` で止まる場合は起こらない。 -/
theorem enumr_pred_twoTX {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 TW : Nat → Prop} {P : St → Prop} {g f : String} {b0 stopT : Bool}
    (htgt : builtinEnumTarget? g =
      some (enumMethod "Enumerator" f [cmpA] [enumOptU] (enumrValsE (enumrPredBody f b0 stopT)), true))
    (hg : g ≠ procCallName) (hms : NoDef ms g) (hvt : ValsTwo h a) (hP : ∀ s : St, s.heap = h → P s)
    (hpack : ChunkStopsETX B X W0 TW
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (Y : Blk) (st : St) (J : Nat → St → Prop) (T : St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJT : ∀ i s (H : Heap), J i s → HeapUpd TW s.heap H → J i { s with heap := H })
    (hTe : ∀ s (e : Env), T s → T { s with env := e })
    (hTT : ∀ s (H : Heap), T s → HeapUpd TW s.heap H → H.length = s.heap.length → T { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd TW s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s p x0 x1, J i s → HeapUpd (fun j => W0 j ∨ TW j) h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ v' s', Y [x0, x1] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        HeapUpd W0 s.heap s'.heap ∧ (v'.truthy = stopT → T s') ∧ (v'.truthy ≠ stopT → J (i + 1) s')) ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) g [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((r = .ok (.bool b0) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ J n s') ∨
        (r = .ok (.bool !b0) ∧ s'.env = st.env ∧ HeapUpd (fun j => W0 j ∨ TW j) h s'.heap ∧ (B → HeapUpd W0 h s'.heap) ∧ T s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s' ∧ (X → HeapUpd W0 h s'.heap))) := by
  let Q' : Error → St → Prop := fun e s => Q e s ∧ ∃ cl msg rv, e = .exc cl msg rv
  obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (B := B) (Q := Q') htgt hg hms hvt hP hpack hR2 Y st J T hst hJe hJT hTe hTT
    (fun e s H ⟨hq, he⟩ hu hl => ⟨hQT e s H hq hu hl, he⟩) hJ0
    (fun i hi s p x0 x1 hJ hu hR hp => (hY i hi s p x0 x1 hJ hu hR hp).imp id
      (fun ⟨cl, msg, rv, s', h1, h2, h3⟩ => .inr ⟨cl, msg, rv, s', h1, h2, fun E => ⟨h3 E, cl, msg, rv, rfl⟩⟩))
  refine ⟨r, s', hrun, ?_⟩
  rcases hcase with h | h | ⟨cl, msg, rv, hr, ⟨hq, _⟩, hX⟩ | ⟨d, w, _, _, ⟨_, cl, msg, rv, he⟩, _⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨cl, msg, rv, hr, hq, hX⟩)
  · cases he

/-- **`enumr_pred_twoTX` の `X` が偽の場合**（`break` のあとだけ `TW` が戻る形。`chunkStopsETX_of_B`）。 -/
theorem enumr_pred_twoTB {B : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 TW : Nat → Prop} {P : St → Prop} {g f : String} {b0 stopT : Bool}
    (htgt : builtinEnumTarget? g =
      some (enumMethod "Enumerator" f [cmpA] [enumOptU] (enumrValsE (enumrPredBody f b0 stopT)), true))
    (hg : g ≠ procCallName) (hms : NoDef ms g) (hvt : ValsTwo h a) (hP : ∀ s : St, s.heap = h → P s)
    (hpack : ChunkStopsETB B W0 TW
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (Y : Blk) (st : St) (J : Nat → St → Prop) (T : St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJT : ∀ i s (H : Heap), J i s → HeapUpd TW s.heap H → J i { s with heap := H })
    (hTe : ∀ s (e : Env), T s → T { s with env := e })
    (hTT : ∀ s (H : Heap), T s → HeapUpd TW s.heap H → H.length = s.heap.length → T { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd TW s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s p x0 x1, J i s → HeapUpd (fun j => W0 j ∨ TW j) h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ v' s', Y [x0, x1] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        HeapUpd W0 s.heap s'.heap ∧ (v'.truthy = stopT → T s') ∧ (v'.truthy ≠ stopT → J (i + 1) s')) ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) g [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((r = .ok (.bool b0) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ J n s') ∨
        (r = .ok (.bool !b0) ∧ s'.env = st.env ∧ HeapUpd (fun j => W0 j ∨ TW j) h s'.heap ∧ (B → HeapUpd W0 h s'.heap) ∧ T s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s')) := by
  obtain ⟨r, s', h1, hc⟩ := enumr_pred_twoTX (X := False) htgt hg hms hvt hP (chunkStopsETX_of_B hpack) hR2 Y st J T Q hst
    hJe hJT hTe hTT hQT hJ0 (fun i hi s p x0 x1 hJ hu hR hp => (hY i hi s p x0 x1 hJ hu hR hp).imp id
      (fun ⟨cl, msg, rv, s', h1, hQ⟩ => ⟨cl, msg, rv, s', h1, False.elim, hQ⟩))
  exact ⟨r, s', h1, hc.imp id (Or.imp id fun ⟨cl, msg, rv, h1, hQ, _⟩ => ⟨cl, msg, rv, h1, hQ⟩)⟩

/-- **値を2つ渡す Enumerator の `any?`・`all?`・`none?` の一般の仕様（回しているあいだだけ番地を書き換える形）**:
`enumr_pred_twoTB` の `B` が偽の場合（`chunkStopsETB_of_ET`）。途中で止まったときのヒープは、`h` から `W0` と `TW` の番地を書き換えた
ものとだけ言う。 -/
theorem enumr_pred_twoT {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 TW : Nat → Prop} {P : St → Prop} {g f : String} {b0 stopT : Bool}
    (htgt : builtinEnumTarget? g =
      some (enumMethod "Enumerator" f [cmpA] [enumOptU] (enumrValsE (enumrPredBody f b0 stopT)), true))
    (hg : g ≠ procCallName) (hms : NoDef ms g) (hvt : ValsTwo h a) (hP : ∀ s : St, s.heap = h → P s)
    (hpack : ChunkStopsET W0 TW
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (Y : Blk) (st : St) (J : Nat → St → Prop) (T : St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJT : ∀ i s (H : Heap), J i s → HeapUpd TW s.heap H → J i { s with heap := H })
    (hTe : ∀ s (e : Env), T s → T { s with env := e })
    (hTT : ∀ s (H : Heap), T s → HeapUpd TW s.heap H → H.length = s.heap.length → T { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd TW s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s p x0 x1, J i s → HeapUpd (fun j => W0 j ∨ TW j) h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ v' s', Y [x0, x1] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        HeapUpd W0 s.heap s'.heap ∧ (v'.truthy = stopT → T s') ∧ (v'.truthy ≠ stopT → J (i + 1) s')) ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) g [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((r = .ok (.bool b0) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ J n s') ∨
        (r = .ok (.bool !b0) ∧ s'.env = st.env ∧ HeapUpd (fun j => W0 j ∨ TW j) h s'.heap ∧ T s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s')) := by
  obtain ⟨r, s', h1, hc⟩ := enumr_pred_twoTB (B := False) htgt hg hms hvt hP (chunkStopsETB_of_ET hpack) hR2 Y st J T Q hst
    hJe hJT hTe hTT hQT hJ0 hY
  exact ⟨r, s', h1, hc.imp_right (Or.imp_left fun ⟨a, b, c, _, d⟩ => ⟨a, b, c, d⟩)⟩

/-- **値を2つ渡す Enumerator の `any?`・`all?`・`none?` の一般の仕様（回しているあいだに書き換える番地がない形）**:
`enumr_pred_twoT` の `TW` が空の場合（`chunkStopsET_of_E`）。 -/
theorem enumr_pred_two {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 : Nat → Prop} {P : St → Prop} {g f : String} {b0 stopT : Bool}
    (htgt : builtinEnumTarget? g =
      some (enumMethod "Enumerator" f [cmpA] [enumOptU] (enumrValsE (enumrPredBody f b0 stopT)), true))
    (hg : g ≠ procCallName) (hms : NoDef ms g) (hvt : ValsTwo h a) (hP : ∀ s : St, s.heap = h → P s)
    (hpack : ChunkStopsE W0
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (Y : Blk) (st : St) (J : Nat → St → Prop) (T : St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hTe : ∀ s (e : Env), T s → T { s with env := e })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s p x0 x1, J i s → HeapUpd W0 h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ v' s', Y [x0, x1] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        HeapUpd W0 s.heap s'.heap ∧ (v'.truthy = stopT → T s') ∧ (v'.truthy ≠ stopT → J (i + 1) s')) ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) g [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((r = .ok (.bool b0) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ J n s') ∨
        (r = .ok (.bool !b0) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ T s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s')) := by
  obtain ⟨r, s', h1, hc⟩ := enumr_pred_twoT (TW := fun _ => False) htgt hg hms hvt hP (chunkStopsET_of_E hpack) hR2 Y st J T Q hst
    hJe (fun i s H hJ hu => by obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu; exact hJh i s t hJ) hTe
    (fun s H hT hu hl => by
      obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu
      obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      simpa using hT)
    (fun e s H hQ hu hl => by
      obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu
      obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      simpa using hQ) hJ0
    (fun i hi s p x0 x1 hJ hu => hY i hi s p x0 x1 hJ (hu.mono fun _ h => h.elim id False.elim))
  exact ⟨r, s', h1, hc.imp_right (Or.imp_left fun ⟨a, b, c, d⟩ => ⟨a, b, c.mono fun _ h => h.elim id False.elim, d⟩)⟩

end SpinelSem
