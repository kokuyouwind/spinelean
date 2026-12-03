import SpinelSem.ChunkErrMoreLemmas

/-!
# 段階78: `take_while` のブロックが、予約された Symbol のキーの例外より前に truthy でない値を返して止まる形

docs/decisions/2026-12-03-shift-uniq-block.md。

段階73・76 の `ChunkErrW` は、`%each_pack` が `n` 個の値を渡したあと例外で止まる形で、ブロックはどれも値を返す（`break` しない）
ことを前提にしていた。ここでは、ブロックが途中で `break` で抜けてもよい形 `ChunkErrStopsW`（`ChunkStopsW` と `ChunkErrW` を
合わせたもの）を置き、予約された Symbol のキーで止まる `chunk` の Enumerator でそれが成り立つことを示す。これで `take_while` の
ブロックが例外より前に truthy でない値を返したときは、例外にならずにそこまでの区切りの配列を返すことが言える。

- `ChunkErrStopsW`・`arr_chunk_p_errStopsK`・`chunkErrStopsW_fwd`・`arr_chunk_y_errStopsK`・`enumr_chunk_pack_errStopsK`・
  `enumr_chunk_pack_errStopsKF`: 受け渡しの段ごとの形（証明は段階73 の `*_errK` に段階72 の `*_stopsK` の `break` の扱いを足したもの）
- `enumr_take_while_errStopsW`: Enumerator の `take_while` の一般の仕様（例外で止まるか、truthy でない値で止まって配列を返すか）
- `enumr_chunk_take_while_errStopsK`: 予約された Symbol のキーで止まる `chunk` の Enumerator の `take_while`
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-- **途中で `break` してもよく、最後は例外で止まる形**: `ChunkErrW` の、ブロックが `break` で外へ抜けてよい形（`ChunkStopsW` と同じ
`Q`）。ブロックが `n` 個の値をどれも受け取って値を返せば例外 `E` で止まり（`J n`）、途中で `break` すればそのまま `Q` で止まる。 -/
def ChunkErrStopsW (W : Nat → Prop) (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat)
    (R : Nat → Heap → Value → Prop) (E : Error) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), P st → HeapUpd W h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R i s.heap v →
      (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ Q (.brkOut d w) s')) →
    ∃ r s', run y st = (r, s') ∧
      ((r = .error E ∧ HeapUpd W h s'.heap ∧ ∃ (e : Env) (F : List Env), J n { s' with env := e, frames := F }) ∨
        (∃ e, r = .error e ∧ Q e s'))

/-! ## `%chunk_p` -/

/-- `arr_chunk_p_errK` の、外のブロックが `break` で抜けてよい形。 -/
theorem arr_chunk_p_errStopsK {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value} {r : String}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r) :
    ChunkErrStopsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) chunkReservedError := by
  intro y st J Q _ hst hJe hJh hJ0 hy
  obtain ⟨h1, h2, h3⟩ := hms
  dsimp only
  rw [table_succ]
  simp only [blockName, methodKey, chunkPName, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrChunkP, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumChunkPE, enumSeqs, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumProcCallE, symIsE, enumPushE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ r S, denote (table ms (k+1)) B { c with blk := some y }
      { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b), (cmpA, Value.ref "Proc" p)],
        out := st.out, heap := st.heap, frames := st.frames } = (r, S) ∧
      ((r = .error chunkReservedError ∧ HeapUpd W h S.heap ∧ J (chunkAccK (ks.zip ys)).2.length S) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ Q (.brkOut d w) S)) := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumS, enumW,
      denoteArgs_nil, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let kxs := ks.zip ys
    let I : Nat → St → Prop := fun i s => i ≤ ks.length ∧ arrGet s.heap b = some ys ∧
      List.lookup selfKey s.env = some (.ref "Array" b) ∧ List.lookup cmpA s.env = some (.ref "Proc" p) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup enumX s.env = none ∧ List.lookup enumY s.env = none ∧ List.lookup cmpVar s.env = none ∧
      ∃ H0 t, s.heap = H0 ++ t ∧ HeapUpd W h H0 ∧ J (chunkAccK (kxs.take i)).2.length { s with heap := H0 } ∧
        ChunkCurK (chunkAccK (kxs.take i)).1 H0.length s
    let Q' : Error → St → Prop := fun e s => (e = chunkReservedError ∧ HeapUpd W h s.heap ∧ J (chunkAccK kxs).2.length s) ∨
      ((∃ d w, e = .brkOut d w) ∧ Q e s)
    have hstep : ∀ i (hi : i < ys.length) s, I i s →
        (∃ v s', BK.run [ys[i]] { c with blk := some y } s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [ys[i]] { c with blk := some y } s = (.error e, s') ∧ Q' e s') := by
      intro i hi s ⟨hij, hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩
      by_cases hle : ks.length ≤ i
      · right
        have hij' : i = ks.length := by omega
        subst hij'
        subst hBK
        have hext : HeapUpd W h s.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
        have hdisp : dispatch (table ms (k + 1)) (s.env.lookup "%a") "call" [ys[ks.length]] { mode := c.mode, fuel := c.fuel, blk := some y }
            { env := s.env.set "%x" ys[ks.length], out := s.out, heap := s.heap, frames := s.frames } =
            (.ok (.sym r), { env := s.env.set "%x" ys[ks.length], out := s.out, heap := s.heap, frames := s.frames }) := by
          simp only [cmpA] at ha'
          rw [Env.lookup_of_lookup ha', dispatch_proc]
          exact hkeyr k _ _ rfl hext
        simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
          Env.lookup_set_self, var, hdisp]
        have hb1 : ∀ c st, binop .eq (.sym r) (.sym "_alone") c st = (.ok (.bool false), st) := fun c st => by
          simp [binop, binopO, evalBinOp, liftE, Value.isObj, hr.2.1]
        have hb2 : ∀ c st, binop .eq (.sym r) (.sym "_separator") c st = (.ok (.bool false), st) := fun c st => by
          simp [binop, binopO, evalBinOp, liftE, Value.isObj, hr.2.2]
        simp [isAVH_sym_symbol, isAVH_sym_nilc, hb1, hb2, dispatch_sym_to_s, dispatch_str_index, reservedSym_index hr,
          Env.lookup_set_self, Env.lookup_set_of_ne, liftE, bindO_ok, raiseCM, raiseCE, hr.2.1, hr.2.2]
        refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨rfl, hext, ?_⟩⟩
        have htk : kxs.take ks.length = kxs := List.take_of_length_le (by simp [kxs]; omega)
        rw [htk] at hJs
        have := hJe _ _ (restoreVars s.env ["%x", "%y", "%c"] ((s.env.set "%x" ys[ks.length]).set "%y" (Value.sym r)))
          (hJh _ _ t hJs)
        simpa [← hH] using this
      have hil : i < ks.length := by omega
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set enumX ys[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hκ : ChunkKey ks[i] := hck _ (List.getElem_mem hil)
      have hext : HeapUpd W h s.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
      have hdisp : dispatch (table ms (k + 1)) (s.env.lookup "%a") "call" [ys[i]] { mode := c.mode, fuel := c.fuel, blk := some y }
          { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames } =
          (.ok ks[i], { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames }) := by
        simp only [cmpA] at ha'
        rw [Env.lookup_of_lookup ha', dispatch_proc]
        exact hkey i hil k _ _ rfl hext
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, var, hdisp]
      rcases (show NormKey ks[i] ∨ DropKey ks[i] ∨ ks[i] = .sym "_alone" from
        hκ.imp_right (fun h => h.elim (fun h => .inl (.inl h)) (fun h => h.elim (fun h => .inl (.inr h)) .inr))) with hN | hD | hal
      · rcases id hN with hp | ⟨sn, hsk, hos⟩
        case' inl => simp [plainKey_sym hp, plainKey_nil hp]
        case' inr =>
          have hS : ∀ H, isAVH H ks[i] "Symbol" = true := fun H => by rw [hsk]; exact isAVH_sym_symbol H sn
          have hts : ∀ call c st, dispatch call ks[i] "to_s" [] c st = (.ok (.str sn), st) := fun call c st => by
            rw [hsk]; exact dispatch_sym_to_s call sn c st
          simp [hS, hts, normKey_binop_sym hN, normKey_ne_alone hN, normKey_ne_sep hN, normKey_nilc hN, dispatch_str_index,
            ordSym_index hos, Env.lookup_set_self, Env.lookup_set_of_ne, liftE, bindO_ok]
        all_goals
          simp only [enumX, enumY, cmpVar] at hx hyv hcv
          have hki : kxs[i]'(by simp [kxs]; omega) = (ks[i], ys[i]) := by simp [kxs]
          have hsucc := chunkAccK_take_succ kxs i (by simp [kxs]; omega)
          rw [hki] at hsucc
          generalize hcs : chunkAccK (kxs.take i) = cs at hJs hcur hsucc
          obtain ⟨cur, acc⟩ := cs
          cases cur with
          | none =>
            have hs0 : s.env.lookup "%s" = .nil := Env.lookup_of_lookup hcur
            simp [hs0, arrLit, allocO, isAVH_nil_nil]
            refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
            rw [chunkStepK_norm _ hN] at hsucc; simp only [chunkStep] at hsucc
            have hL : H0.length ≤ s.heap.length := by rw [hH]; simp
            refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, H0, t ++ [.arr [ys[i]]], by simp [hH], hH0, ?_, ?_⟩
            · exact arrGet_append_list hb _
            all_goals try simp only [lookup_restore_xyc hx hyv hcv]
            · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
            · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
            · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
            · simp [enumX]
            · simp [enumY]
            · simp [cmpVar]
            · rw [hsucc]; exact hJe _ _ _ hJs
            · rw [hsucc]
              simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv]
              refine ⟨hN, by simp [lookup_set_ne, lookup_set_self, enumW], s.heap.length, by simp [lookup_set_ne, lookup_set_self, enumS], hL, ?_⟩
              simp [arrGet]
          | some wr =>
            obtain ⟨wk, run⟩ := wr
            obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
            have hs0 : s.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
            have hw0 : s.env.lookup "%w" = wk := Env.lookup_of_lookup hw
            have hbl : b < h.length := arrGet_lt ha
            have hH0l : h.length ≤ H0.length := hH0.1
            have hbq : b ≠ q := by omega
            have hql : q < s.heap.length := arrGet_lt hqa
            simp [hs0, hw0, arrLit, allocO, isAVH_arr_nil, normKey_eq hN hwk]
            rw [chunkStepK_norm _ hN] at hsucc; simp only [chunkStep] at hsucc
            by_cases hk : wk = ks[i]
            · subst hk
              simp only [ite_true] at hsucc
              have hpush : ∀ E : Env, arraySendO c.mode q "<<" [ys[i]] { env := E, out := s.out, heap := s.heap, frames := s.frames } =
                  (.ok (.ref "Array" q), { env := E, out := s.out, heap := s.heap.set q (.arr (run ++ [ys[i]])), frames := s.frames }) := by
                intro E; simp [arraySendO, hqa, St.setHeap]
              simp [Env.lookup_set_of_ne, Env.lookup_set_self, hs0, dispatch_array, hpush]
              refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
              obtain ⟨t', ht'⟩ := set_append_ext (t := t) hq (.arr (run ++ [ys[i]]))
              refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, H0, t', by rw [hH, ht'], hH0, ?_, ?_⟩
              · simp only; rw [arrGet_set_ne hbq.symm]; exact hb
              all_goals try simp only [lookup_restore_xyc hx hyv hcv]
              · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
              · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
              · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
              · simp [enumX]
              · simp [enumY]
              · simp [cmpVar]
              · rw [hsucc]; exact hJe _ _ _ hJs
              · rw [hsucc]
                simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv]
                refine ⟨hwk, by simpa [lookup_set_ne, enumW] using hw, q, by simpa [lookup_set_ne, enumS] using hsq, hq, ?_⟩
                exact arrGet_set_self hql _
            · simp only [hk, ite_false] at hsucc
              have hdk : decide (wk = ks[i]) = false := by simp [hk]
              simp [hk, hdk, Env.lookup_set_of_ne, Env.lookup_set_self, hs0, hw0, isAVH_arr_nil, arrLit, allocO]
              have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" ks[i]) = some (.bool true) := by
                simpa [lookup_set_ne, blockMarker] using hm
              obtain ⟨rest, hrest⟩ := chunkAccK_take_prefix kxs (i + 1)
              rw [hsucc] at hrest
              have hlt : acc.length < (chunkRunsK kxs).length := by rw [hrest]; simp
              have hget : (chunkRunsK kxs)[acc.length] = (wk, run) := by
                simp only [hrest, List.append_assoc, List.singleton_append]; simp
              have hJ2 : J acc.length (St.mk ((s.env.set "%x" ys[i]).set "%y" ks[i]) s.out
                  (s.heap ++ [.arr [wk, .ref "Array" q]]) s.frames) := by
                have := hJh _ _ (t ++ [.arr [wk, .ref "Array" q]]) hJs
                have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" ks[i]) this
                simpa [hH] using this
              have hR : runRF h.length (chunkRunsK kxs) acc.length (s.heap ++ [.arr [wk, .ref "Array" q]]) (.ref "Array" s.heap.length) :=
                ⟨hlt, s.heap.length, q, rfl, hext.1, by omega, by simp [hget], by rw [hget]; exact arrGet_append_list hqa _⟩
              have hltA : acc.length < (chunkAccK kxs).2.length := by
                obtain ⟨more, hmo⟩ := chunkAccK_take_acc_prefix kxs (i + 1); rw [hmo, hsucc]; simp
              rcases hy acc.length hltA _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) (runRF_done hR hltA) with ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, -, hQ3⟩
              rotate_left
              · simp [yieldM, yieldO, hm2, hy3, bindO]
                exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨⟨d3, w3, rfl⟩, hQ3⟩⟩
              simp only [yieldM, yieldO, hm2, hy3]
              simp [bindO, he3, Env.lookup_set_of_ne, Env.lookup_set_self]
              refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
              refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, s3.heap, [.arr [ys[i]]], rfl,
                (hext.trans (HeapUpd.append _ _ _)).trans hu3, ?_, ?_⟩
              · simp only; exact arrGet_append_list (hu3.arrGet hbW (arrGet_append_list hb _)) _
              all_goals try simp only [lookup_restore_xyc hx hyv hcv, he3]
              · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
              · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
              · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
              · simp [enumX]
              · simp [enumY]
              · simp [cmpVar]
              · rw [hsucc]; simpa using hJe _ _ _ hJ3
              · rw [hsucc]
                simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv, he3]
                refine ⟨hN, by simp [lookup_set_ne, lookup_set_self, enumW], s3.heap.length,
                  by simp [lookup_set_ne, lookup_set_self, enumS], Nat.le_refl _, ?_⟩
                simp [arrGet]
      · rcases id hD with hnil | hsep
        case' inl =>
          have hn1 : ∀ H, isAVH H ks[i] "NilClass" = true := fun H => by rw [hnil]; exact isAVH_nil_nil H
          have hn2 : ∀ H, isAVH H ks[i] "Symbol" = false := fun H => by rw [hnil]; exact isAVH_nil_symbol H
          simp [hn1, hn2, Env.lookup_set_self, Env.lookup_set_of_ne, liftE, bindO_ok]
        case' inr =>
          have hn1 : ∀ H, isAVH H ks[i] "NilClass" = false := fun H => by rw [hsep]; exact isAVH_sym_nilc H _
          have hn2 : ∀ H, isAVH H ks[i] "Symbol" = true := fun H => by rw [hsep]; exact isAVH_sym_symbol H _
          have hb1 : ∀ c st, binop .eq ks[i] (.sym "_alone") c st = (.ok (.bool false), st) := fun c st => by
            rw [hsep]; simp [binop, binopO, evalBinOp, liftE, Value.isObj]
          have hb2 : ∀ c st, binop .eq ks[i] (.sym "_separator") c st = (.ok (.bool true), st) := fun c st => by
            rw [hsep]; simp [binop, binopO, evalBinOp, liftE, Value.isObj]
          simp [hn1, hn2, hb1, hb2, Env.lookup_set_self, Env.lookup_set_of_ne, liftE, bindO_ok]
        all_goals
          simp only [enumX, enumY, cmpVar] at hx hyv hcv
          have hki : kxs[i]'(by simp [kxs]; omega) = (ks[i], ys[i]) := by simp [kxs]
          have hsucc := chunkAccK_take_succ kxs i (by simp [kxs]; omega)
          rw [hki] at hsucc
          generalize hcs : chunkAccK (kxs.take i) = cs at hJs hcur hsucc
          obtain ⟨cur, acc⟩ := cs
          simp only [chunkStepK, hD, ite_true] at hsucc
          cases cur with
          | none =>
            have hs0 : s.env.lookup "%s" = .nil := Env.lookup_of_lookup hcur
            simp [hs0, isAVH_nil_nil]
            refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
            refine ⟨by omega, hb, ?_, ?_, ?_, ?_, ?_, ?_, H0, t, hH, hH0, ?_, ?_⟩
            all_goals try simp only [lookup_restore_xyc hx hyv hcv]
            · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
            · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
            · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
            · simp [enumX]
            · simp [enumY]
            · simp [cmpVar]
            · rw [hsucc]; simpa using hJe _ _ _ hJs
            · rw [hsucc]
              simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv]
              simp [lookup_set_self, enumS]
          | some wr =>
            obtain ⟨wk, run⟩ := wr
            obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
            have hs0 : s.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
            have hw0 : s.env.lookup "%w" = wk := Env.lookup_of_lookup hw
            have hbl : b < h.length := arrGet_lt ha
            have hH0l : h.length ≤ H0.length := hH0.1
            have hql : q < s.heap.length := arrGet_lt hqa
            simp [hs0, hw0, arrLit, allocO, isAVH_arr_nil]
            have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" ks[i]) = some (.bool true) := by
              simpa [lookup_set_ne, blockMarker] using hm
            obtain ⟨rest, hrest⟩ := chunkAccK_take_prefix kxs (i + 1)
            rw [hsucc] at hrest
            have hlt : acc.length < (chunkRunsK kxs).length := by rw [hrest]; simp
            have hget : (chunkRunsK kxs)[acc.length] = (wk, run) := by
              simp only [hrest, List.append_assoc, Option.toList_some, List.singleton_append]; simp
            have hJ2 : J acc.length (St.mk ((s.env.set "%x" ys[i]).set "%y" ks[i]) s.out
                (s.heap ++ [.arr [wk, .ref "Array" q]]) s.frames) := by
              have := hJh _ _ (t ++ [.arr [wk, .ref "Array" q]]) hJs
              have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" ks[i]) this
              simpa [hH] using this
            have hR : runRF h.length (chunkRunsK kxs) acc.length (s.heap ++ [.arr [wk, .ref "Array" q]])
                (.ref "Array" s.heap.length) :=
              ⟨hlt, s.heap.length, q, rfl, hext.1, by omega, by simp [hget], by rw [hget]; exact arrGet_append_list hqa _⟩
            have hltA : acc.length < (chunkAccK kxs).2.length := by
              obtain ⟨more, hmo⟩ := chunkAccK_take_acc_prefix kxs (i + 1); rw [hmo, hsucc]; simp
            rcases hy acc.length hltA _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) (runRF_done hR hltA) with ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, -, hQ3⟩
            rotate_left
            · simp [yieldM, yieldO, hm2, hy3, bindO]
              exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨⟨d3, w3, rfl⟩, hQ3⟩⟩
            simp only [yieldM, yieldO, hm2, hy3]
            simp [bindO, he3, Env.lookup_set_of_ne, Env.lookup_set_self]
            refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
            refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, s3.heap, [], by simp,
              (hext.trans (HeapUpd.append _ _ _)).trans hu3, ?_, ?_⟩
            · simp only; exact hu3.arrGet hbW (arrGet_append_list hb _)
            all_goals try simp only [lookup_restore_xyc hx hyv hcv, he3]
            · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
            · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
            · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
            · simp [enumX]
            · simp [enumY]
            · simp [cmpVar]
            · rw [hsucc]; simpa using hJe _ _ _ hJ3
            · rw [hsucc]
              simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv, he3]
              simp [lookup_set_self, enumS]
      · have hn1 : ∀ H, isAVH H ks[i] "NilClass" = false := fun H => by rw [hal]; exact isAVH_sym_nilc H _
        have hn2 : ∀ H, isAVH H ks[i] "Symbol" = true := fun H => by rw [hal]; exact isAVH_sym_symbol H _
        have hb1 : ∀ c st, binop .eq ks[i] (.sym "_alone") c st = (.ok (.bool true), st) := fun c st => by
          rw [hal]; simp [binop, binopO, evalBinOp, liftE, Value.isObj]
        have hnD : ¬ DropKey ks[i] := by rw [hal]; simp [DropKey]
        simp [hn1, hn2, hb1, Env.lookup_set_self, Env.lookup_set_of_ne, liftE, bindO_ok]
        simp only [enumX, enumY, cmpVar] at hx hyv hcv
        have hki : kxs[i]'(by simp [kxs]; omega) = (ks[i], ys[i]) := by simp [kxs]
        have hsucc := chunkAccK_take_succ kxs i (by simp [kxs]; omega)
        rw [hki] at hsucc
        generalize hcs : chunkAccK (kxs.take i) = cs at hJs hcur hsucc
        obtain ⟨cur, acc⟩ := cs
        simp only [chunkStepK] at hsucc
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnD), ite_eq_left_of_eq_true _ _ (eq_true hal)] at hsucc
        cases cur with
        | none =>
          have hs0 : s.env.lookup "%s" = .nil := Env.lookup_of_lookup hcur
          simp [hs0, isAVH_nil_nil, arrLit, allocO]
          have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" ks[i]) = some (.bool true) := by
            simpa [lookup_set_ne, blockMarker] using hm
          have hruns : ∃ rest, chunkRunsK kxs = acc ++ [(.sym "_alone", [ys[i]])] ++ rest := by
            obtain ⟨rest, hrest⟩ := chunkAccK_take_prefix kxs (i + 1)
            rw [hsucc] at hrest
            exact ⟨rest, by simpa using hrest⟩
          obtain ⟨rest, hrest⟩ := hruns
          have hlt : acc.length < (chunkRunsK kxs).length := by rw [hrest]; simp
          have hget : (chunkRunsK kxs)[acc.length] = (.sym "_alone", [ys[i]]) := by
            simp only [hrest, List.append_assoc, List.singleton_append]; simp
          have hJ2 : J acc.length (St.mk ((s.env.set "%x" ys[i]).set "%y" ks[i]) s.out
              (s.heap ++ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s.heap.length]]) s.frames) := by
            have := hJh _ _ (t ++ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s.heap.length]]) hJs
            have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" ks[i]) this
            simpa [hH] using this
          have hR : runRF h.length (chunkRunsK kxs) acc.length
              (s.heap ++ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s.heap.length]]) (.ref "Array" (s.heap.length + 1)) :=
            ⟨hlt, s.heap.length + 1, s.heap.length, rfl, by have := hext.1; omega, hext.1,
              by simp [hget, arrGet, List.getElem?_append_right], by simp [hget, arrGet]⟩
          have hltA : acc.length < (chunkAccK kxs).2.length := by
            obtain ⟨more, hmo⟩ := chunkAccK_take_acc_prefix kxs (i + 1); rw [hmo, hsucc]; simp
          rcases hy acc.length hltA _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) (runRF_done hR hltA) with ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, -, hQ3⟩
          rotate_left
          · simp [yieldM, yieldO, hm2, hy3, bindO]
            exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨⟨d3, w3, rfl⟩, hQ3⟩⟩
          simp only [yieldM, yieldO, hm2, hy3]
          simp [bindO, he3, Env.lookup_set_of_ne, Env.lookup_set_self]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, s3.heap, [], by simp,
            (hext.trans (HeapUpd.append _ _ _)).trans hu3, ?_, ?_⟩
          · simp only; exact hu3.arrGet hbW (arrGet_append_list hb _)
          all_goals try simp only [lookup_restore_xyc hx hyv hcv, he3]
          · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
          · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp [enumX]
          · simp [enumY]
          · simp [cmpVar]
          · rw [hsucc]; simpa using hJe _ _ _ hJ3
          · rw [hsucc]
            simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv, he3]
            simp [lookup_set_self, enumS]
        | some wr =>
          obtain ⟨wk, run⟩ := wr
          obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
          have hs0 : s.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
          have hw0 : s.env.lookup "%w" = wk := Env.lookup_of_lookup hw
          have hbl : b < h.length := arrGet_lt ha
          have hH0l : h.length ≤ H0.length := hH0.1
          have hql : q < s.heap.length := arrGet_lt hqa
          simp [hs0, hw0, arrLit, allocO, isAVH_arr_nil]
          have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" ks[i]) = some (.bool true) := by
            simpa [lookup_set_ne, blockMarker] using hm
          have hruns : ∃ rest, chunkRunsK kxs = acc ++ [(wk, run), (.sym "_alone", [ys[i]])] ++ rest := by
            obtain ⟨rest, hrest⟩ := chunkAccK_take_prefix kxs (i + 1)
            rw [hsucc] at hrest
            exact ⟨rest, by simpa using hrest⟩
          obtain ⟨rest, hrest⟩ := hruns
          have hlt : acc.length < (chunkRunsK kxs).length := by rw [hrest]; simp
          have hlt2 : acc.length + 1 < (chunkRunsK kxs).length := by rw [hrest]; simp
          have hget : (chunkRunsK kxs)[acc.length] = (wk, run) := by
            simp only [hrest, List.append_assoc]; simp
          have hget2 : (chunkRunsK kxs)[acc.length + 1] = (.sym "_alone", [ys[i]]) := by
            simp only [hrest, List.append_assoc]; simp
          have hJ2 : J acc.length (St.mk ((s.env.set "%x" ys[i]).set "%y" ks[i]) s.out
              (s.heap ++ [.arr [wk, .ref "Array" q]]) s.frames) := by
            have := hJh _ _ (t ++ [.arr [wk, .ref "Array" q]]) hJs
            have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" ks[i]) this
            simpa [hH] using this
          have hR : runRF h.length (chunkRunsK kxs) acc.length (s.heap ++ [.arr [wk, .ref "Array" q]])
              (.ref "Array" s.heap.length) :=
            ⟨hlt, s.heap.length, q, rfl, hext.1, by omega, by simp [hget], by rw [hget]; exact arrGet_append_list hqa _⟩
          have hltA : acc.length < (chunkAccK kxs).2.length := by
            obtain ⟨more, hmo⟩ := chunkAccK_take_acc_prefix kxs (i + 1); rw [hmo, hsucc]; simp
          rcases hy acc.length hltA _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) (runRF_done hR hltA) with ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, -, hQ3⟩
          rotate_left
          · simp [yieldM, yieldO, hm2, hy3, bindO]
            exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨⟨d3, w3, rfl⟩, hQ3⟩⟩
          simp only [yieldM, yieldO, hm2, hy3]
          simp [bindO, he3, Env.lookup_set_of_ne, Env.lookup_set_self, arrLit, allocO]
          have hext3 : HeapUpd W h s3.heap := (hext.trans (HeapUpd.append _ _ _)).trans hu3
          have hJ4 : J (acc.length + 1) (St.mk ((s.env.set "%x" ys[i]).set "%y" ks[i]) s3.out
              (s3.heap ++ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s3.heap.length]]) s3.frames) := by
            have := hJh _ _ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s3.heap.length]] hJ3
            have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" ks[i]) this
            simpa using this
          have hR2 : runRF h.length (chunkRunsK kxs) (acc.length + 1)
              (s3.heap ++ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s3.heap.length]])
              (.ref "Array" (s3.heap.length + 1)) :=
            ⟨hlt2, s3.heap.length + 1, s3.heap.length, rfl, by have := hext3.1; omega, hext3.1,
              by simp [hget2, arrGet, List.getElem?_append_right], by simp [hget2, arrGet]⟩
          have hltA2 : acc.length + 1 < (chunkAccK kxs).2.length := by
            obtain ⟨more, hmo⟩ := chunkAccK_take_acc_prefix kxs (i + 1); rw [hmo, hsucc]; simp
          rcases hy (acc.length + 1) hltA2 _ _ hJ4 (hext3.trans (HeapUpd.append _ _ _)) (runRF_done hR2 hltA2) with ⟨v5, s5, hy5, he5, hu5, hJ5⟩ | ⟨d5, w5, s5, hy5, -, hQ5⟩
          rotate_left
          · simp [yieldM, yieldO, hm2, hy5, bindO]
            exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨⟨d5, w5, rfl⟩, hQ5⟩⟩
          simp [hm2, hy5, he5]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, s5.heap, [], by simp,
            (hext3.trans (HeapUpd.append _ _ _)).trans hu5, ?_, ?_⟩
          · exact hu5.arrGet hbW (arrGet_append_list (hu3.arrGet hbW (arrGet_append_list hb _)) _)
          all_goals try simp only [lookup_restore_xyc hx hyv hcv, he5]
          · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
          · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp [enumX]
          · simp [enumY]
          · simp [cmpVar]
          · rw [hsucc]; simpa using hJe _ _ _ hJ5
          · rw [hsucc]
            simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv, he5]
            simp [lookup_set_self, enumS]
    have h0 : I 0 { env := [("%w", Value.nil), ("%s", Value.nil), ("%block", Value.bool true), ("self", Value.ref "Array" b),
        ("%a", Value.ref "Proc" p)], out := st.out, heap := st.heap, frames := st.frames } := by
      refine ⟨Nat.zero_le _, hst.arrGet hbW ha, rfl, rfl, rfl, rfl, rfl, rfl, st.heap, [], by simp,
        hst, ?_, rfl⟩
      simpa [chunkAccK] using hJe _ _ _ hJ0
    rcases each_arr_stops (mode := c.mode) I Q' (fun i s hI => hI.2.1) hstep hfuel h0 with ⟨s', -, hI⟩ | ⟨e, s', hloop, hQ⟩
    · exact absurd hI.1 (by omega)
    · simp only [Block.run] at hloop ⊢
      rw [hloop]
      rcases hQ with ⟨rfl, hh, hJ⟩ | ⟨⟨d, w, rfl⟩, hQ⟩
      · simp [bindO, brkResult, chunkReservedError]
        exact ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨rfl, hh, hJ⟩⟩
      · simp [bindO, brkResult]
        exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨d, w, rfl, hQ⟩⟩
  obtain ⟨r, S, hS, hcase⟩ := key
  rw [hS]
  rcases hcase with ⟨rfl, hSh, hSJ⟩ | ⟨d, w, rfl, hQ⟩
  · exact ⟨_, _, rfl, .inl ⟨by simp [chunkReservedError], hSh, S.env, S.frames, by simpa using hSJ⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩


/-! ## 受け渡しの段（`%chunk_y`・`%each_pack`） -/

/-- **受け渡しの段**: `chunkErrW_fwd` と `chunkStopsW_fwd` を合わせた形。中が例外で止まれば同じ例外で止まり、外のブロックが
`break` すれば、その行き先は受け渡しの呼び出しより外なので素通りする。 -/
theorem chunkErrStopsW_fwd {W : Nat → Prop} {inner : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} {cl m : String} {rv : Value}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkErrStopsW W inner (fun _ => True) h n R (.exc cl m rv)) (call : Callee) (c0 : Ctx) :
    ChunkErrStopsW W (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R (.exc cl m rv) := by
  intro Y st J Q ⟨hm, hx, hls⟩ hst hJe hJh hJ0 hY
  let E0 := st.env
  let J' : Nat → St → Prop := fun i s => ∃ F, s.frames = E0 :: F ∧ J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧ Q e s
  obtain ⟨r, s', hrun, hcase⟩ := hin
    (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))
    { st with frames := E0 :: st.frames } J' Q' trivial hst
    (fun i s e ⟨F, hF, hJ⟩ => ⟨F, hF, hJe _ _ e hJ⟩)
    (fun i s t ⟨F, hF, hJ⟩ => ⟨F, hF, hJh _ _ t hJ⟩)
    ⟨st.frames, rfl, by simpa using hJ0⟩ (by
      intro i hi s v ⟨F, hF, hJs⟩ hext hR
      have hm1 : List.lookup blockMarker (E0.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hJ1 : J i { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      rcases hY i hi _ v hJ1 hext hR with ⟨v', s2, hY2, he2, ht2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hQ⟩
      · left
        refine ⟨v', { s2 with env := s.env, frames := E0 :: s2.frames }, ?_, rfl, ht2, s2.frames, rfl, ?_⟩
        · rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, Env.lookup_set_self,
            yieldM, yieldO, hm1, hY2]
          simp at he2
          rw [he2, hrs _ _ hx hls]
        · simpa using hJe _ _ s.env hJ2
      · right
        refine ⟨d, w, s2, ?_, by simp; omega, d, w, rfl, hd, hQ⟩
        rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, Env.lookup_set_self,
          yieldM, yieldO, hm1, hY2])
  rcases hcase with ⟨rfl, hh', e, F, ⟨F', hF, hJn⟩⟩ | ⟨e, rfl, d, w, rfl, hd, hQ⟩
  · refine ⟨_, excFix (popFrameSt st) (.exc cl m rv) s', ?_, .inl ⟨rfl, hh', e, F', ?_⟩⟩
    · simp only [callBlockO]
      erw [hrun]
    · simpa [popFrameSt] using hJn
  · refine ⟨_, s', ?_, .inr ⟨_, rfl, hQ⟩⟩
    simp only [callBlockO]
    erw [hrun]
    simp [Nat.ne_of_lt hd]

/-- 組の配列 `[xs, pr]` の `%chunk_y`（`arr_chunk_y_errK` の、外のブロックが `break` で抜けてよい形）。 -/
theorem arr_chunk_y_errStopsK {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value} {r : String}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&") (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r) :
    ChunkErrStopsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) chunkReservedError := by
  intro Y st J Q _ hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms1
  dsimp only
  rw [table_succ]
  simp only [blockName, methodKey, chunkYName, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrChunkY, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, withHomeO, catchRetO, enumChunkFwdE, Expr.hasProcRet, Expr.hasProcRetList]
  have hw' : arrGet st.heap w = some [.ref "Array" b, .ref "Proc" p] := hst.arrGet hwW hw
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, Env.lookup, selfKey, denoteArgs_cons, denoteArgs_nil,
    dispatch_array, arraySendO, hw', arrIndex, blockMarker, normIndex]
  rw [sendBlock_array_enum _ _ (by decide)]
  have hin := arr_chunk_p_errStopsK (k := k) hms2 hbW ha hj hfuel hkey hkeyr hck hr
  have hfw := chunkErrStopsW_fwd (ls := [enumX]) (fun E v hx _ => restore_x_set hx v) hin (table ms (k + 2))
    { c with blk := some Y }
  obtain ⟨r', s', hr', hcase⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Array" w)] st.out
    st.heap st.frames) J (fun e s => (∃ d w, e = .brkOut d w) ∧ Q e s) ⟨rfl, rfl, by simp [enumX]⟩ hst hJe hJh (by simpa using hJe _ _ _ hJ0) (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp id
      (fun ⟨d, w, s', h1, h2, h3⟩ => ⟨d, w, s', h1, h2, ⟨d, w, rfl⟩, h3⟩))
  dsimp only [blockM] at hr' ⊢
  simp only [denote] at hr'
  rw [hr']
  rcases hcase with ⟨rfl, hh', e, F, hJn⟩ | ⟨e, rfl, hQ⟩
  · exact ⟨_, s', rfl, .inl ⟨by simp [chunkReservedError], hh', e, F, hJn⟩⟩
  · obtain ⟨⟨d, w, rfl⟩, hQ⟩ := hQ
    exact ⟨_, s', rfl, .inr ⟨_, rfl, hQ⟩⟩

/-- `chunk` の Enumerator の `%each_pack`（`enumr_chunk_pack_errK` の、外のブロックが `break` で抜けてよい形）。 -/
theorem enumr_chunk_pack_errStopsK {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {r : String}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r) :
    ChunkErrStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) chunkReservedError := by
  intro Y st J Q _ hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms0
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hf' : fieldsGet st.heap a = some fs := hst.fieldsGet haW hf
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  have hcs : caseSelect c.mode (Value.sym "%chunk_y") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 19 := by
    cases c.mode <;> rfl
  simp only [caseM, hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 19 (by decide)]
  simp [enumrKinds, enumrCallE, enumrValueKinds, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_array_enum _ _ (by decide)]
  have hin := arr_chunk_y_errStopsK (k := k) (c := c) hms1 hms2 hwW hbW hw ha hj hfuel hkey hkeyr hck hr
  have hfw := chunkErrStopsW_fwd (ls := [enumX, enumY]) (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    hin (table ms (k + 3)) { c with blk := some Y }
  obtain ⟨r', s', hr', hcase⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Enumerator" a)] st.out
    st.heap st.frames) J (fun e s => (∃ d w, e = .brkOut d w) ∧ Q e s) ⟨rfl, rfl, by simp [enumX, enumY]⟩ hst hJe hJh (by simpa using hJe _ _ _ hJ0) (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp id
      (fun ⟨d, w, s', h1, h2, h3⟩ => ⟨d, w, s', h1, h2, ⟨d, w, rfl⟩, h3⟩))
  dsimp only [blockM] at hr' ⊢
  simp only [denote] at hr'
  dsimp only [chunkYName] at hr'
  rw [hr']
  rcases hcase with ⟨rfl, hh', e, F, hJn⟩ | ⟨e, rfl, hQ⟩
  · exact ⟨_, s', rfl, .inl ⟨by simp [chunkReservedError], hh', e, F, hJn⟩⟩
  · obtain ⟨⟨d, w, rfl⟩, hQ⟩ := hQ
    exact ⟨_, s', rfl, .inr ⟨_, rfl, hQ⟩⟩

/-- `enumr_chunk_pack_errStopsK` の、結果の配列（番地 `h.length`）を書き換えてよい形（`take_while` が使う形）。 -/
theorem enumr_chunk_pack_errStopsKF {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {r : String}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r) :
    ChunkErrStopsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) (chunkAccK (ks.zip ys)).2.length
      (runRF (h.length + 1) (chunkAccK (ks.zip ys)).2) chunkReservedError := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have := enumr_chunk_pack_errStopsK (W := (· = h.length)) (k := k) (c := c)
    hms0 hms1 hms2 (by omega) (by omega) (by omega) (fieldsGet_append_list hf [HeapObj.arr []]) hrecv hmeth
    (arrGet_append_list hw _) (arrGet_append_list ha _) hj hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (heapUpd_alloc_mono hu))
    (fun k' c' s hm hu => hkeyr k' c' s hm (heapUpd_alloc_mono hu)) hck hr
  simpa using this

/-! ## Enumerator の `take_while` -/

/-- **Enumerator の `take_while` の一般の仕様（例外で止まりうる形）**: `enumr_take_while_stopsW` と `enumr_take_while_errW` を合わせた形。
`%each_pack` が `n` 個の値を渡したあと例外で止まり、途中でブロックの `break` を素通りさせるなら（`ChunkErrStopsW`）、`take_while` は、
ブロックの値がどれも truthy なら `n` 個を集めたあと同じ例外で止まり（`J n vs`）、truthy でない値が来たらそこで止めて、それまでに
集めた値の配列を返す（`S vs`）。 -/
theorem enumr_take_while_errStopsW {ms : Methods} {k a n : Nat} {cl m : String} {rv : Value} {c : Ctx} {h : Heap}
    {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#take_while&")
    (hpack : ChunkErrStopsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (S : List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hSe : ∀ vs s (e : Env), S vs s → S vs { s with env := e })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        (if v'.truthy then J (i + 1) (vs ++ [v]) s' else S vs s')) :
    (∃ s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl m rv), s') ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (vs : List Value) (e : Env) (F : List Env), vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
        J n vs { s' with env := e, frames := F }) ∨
    (∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ arrGet s'.heap h.length = some vs ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ S vs s') := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrTakeWhileBody.hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrTakeWhile]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod, hpr, withHomeO_false]
  simp [enumrTakeWhileBody, enumNeedBlockE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    enumPushE, Methods.find?, MethodDef.optOk, MethodDef.withDefaults, defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" q), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F vs, s.frames = E :: F ∧ F.length = st.frames.length ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    vs.length = i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := F }
  let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ ∃ E F vs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ arrGet s.heap q = some vs ∧
    HeapUpd (· = q) (st.heap ++ [HeapObj.arr []]) s.heap ∧ S vs { s with frames := F }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  obtain ⟨r, s', hrun, hcase⟩ := hpack YB
    (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) J' Q trivial (HeapUpd.refl _ _)
    (fun i s e ⟨E, F, vs, hF, h0, h1, h2, h3, h4, h5, h6, h7, hJ⟩ => ⟨E, F, vs, hF, h0, h1, h2, h3, h4, h5, h6, h7, hJe _ _ _ e hJ⟩)
    (fun i s t ⟨E, F, vs, hF, h0, h1, h2, h3, h4, h5, h6, h7, hJ⟩ =>
      ⟨E, F, vs, hF, h0, h1, h2, h3, h4, h5, h6, arrGet_append_list h7 t, hJh _ _ _ t hJ⟩)
    hJ'0 (by
      intro i hi s v ⟨E, F, vs, hF, hFl, hr, hm, hx, hy, hc, hvl, hva, hJs⟩ hus hR
      subst hYB
      have hus' : HeapUpd (fun j => st.heap.length ≤ j) st.heap s.heap :=
        HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hus)
      have hJ1 : J i vs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs
      obtain ⟨v', s2, hY2, he2, hf2, ⟨t, ht⟩, hJ2⟩ := hY i hi vs _ v hJ1 hus' (arrGet_lt hva) hR
      have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" q := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
      have hq2 : arrGet s2.heap q = some vs := by rw [ht]; exact arrGet_append_list hva _
      have hql : q < s2.heap.length := arrGet_lt hq2
      simp at he2 hf2
      by_cases hv' : v'.truthy = true
      · left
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
        · simp only [hv', ite_true] at hJ2
          refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs ++ [v], rfl, by rw [hf2, hFl], ?_, ?_, ?_, ?_, ?_,
            by simp [hvl], arrGet_set_self hql _, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ _ s.env (hJq _ _ _ (.arr (vs ++ [v])) hJ2)
            simpa using this
      · right
        refine ⟨F.length, .nil, St.mk s.env s2.out s2.heap
          (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, by simp [hFl], by rw [hFl], ?_⟩
        · rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
            yieldM, yieldO, hm1, hY2, hv', he2, breakM, RubyM.throw]
        · simp only [hv'] at hJ2
          refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs, rfl, ?_, hq2, ?_, ?_⟩
          · simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
            simp [lookup_set_ne, hr]
          · rw [ht]; exact hus.trans (HeapUpd.append _ _ _)
          · have := hSe _ _ s.env hJ2
            simpa using this)
  rcases hcase with ⟨rfl, hu, e, F', E, F, vs, hF, -, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ | ⟨e, rfl, rfl, E, F, vs, hF, hr, hva, hu, hSn⟩
  · left
    have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [excFix_exc]
    refine ⟨_, rfl, heapUpd_alloc_mono hu, vs, hvl, by simpa [popFrameSt] using hva, e, F, by simpa [popFrameSt] using hJn⟩
  · right
    have hcb := callBlockO_brkOut (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [hr]
    refine ⟨vs, _, rfl, rfl, hva, ?_, by simpa using hSe _ _ st.env hSn⟩
    exact HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hu)

/-! ## 予約された Symbol のキーで止まる `chunk` の Enumerator の `take_while` -/

/-- **`chunk` の Enumerator の `take_while`（予約された Symbol のキーで止まりうる形）**: `xs` の先頭の `ks.length` 個のキーが
`ChunkKey` で次のキーが予約された Symbol のとき、それまでに閉じた区切りを `rs` とする。ブロックの値の真偽が区切りごとに `sel` で
決まるなら、`take_while` は、`rs` のどの区切りでも `sel` が真なら（`rs.all sel`）区切りを全部集めたあと RuntimeError
（`chunkReservedError`）で止まり、そうでなければ例外にならずに `rs.takeWhile sel` を表す新しい配列を返す。 -/
theorem enumr_chunk_take_while_errStopsK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {r : String} {sel : Value × List Value → Bool}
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
    (hY : ∀ i (hi : i < (chunkAccK (ks.zip ys)).2.length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        I s' ∧ v'.truthy = sel (chunkAccK (ks.zip ys)).2[i]) :
    ((chunkAccK (ks.zip ys)).2.all sel = true ∧
      ∃ s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.error chunkReservedError, s') ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
        ∃ (vs : List Value) (e : Env) (F : List Env), arrGet s'.heap h.length = some vs ∧
          RunsAtF (h.length + 1) s'.heap vs (chunkAccK (ks.zip ys)).2 ∧ I { s' with env := e, frames := F }) ∨
    ((chunkAccK (ks.zip ys)).2.all sel = false ∧
      ∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok (.ref "Array" h.length), s') ∧
        s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
        RunsAtF (h.length + 1) s'.heap vs ((chunkAccK (ks.zip ys)).2.takeWhile sel) ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap) := by
  let rs := (chunkAccK (ks.zip ys)).2
  rcases enumr_take_while_errStopsW hms
    (enumr_chunk_pack_errStopsKF (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey hkeyr hck hr) Y st
    (fun i vs s => I s ∧ (rs.take i).all sel = true ∧ RunsAtF (h.length + 1) s.heap vs (rs.take i))
    (fun vs s => I s ∧ rs.all sel = false ∧ RunsAtF (h.length + 1) s.heap vs (rs.takeWhile sel)) hst
    (fun _ _ _ e ⟨hi, hd, hp⟩ => ⟨hIe _ e hi, hd, hp⟩)
    (fun _ _ _ t ⟨hi, hd, hp⟩ => ⟨hIh _ t hi, hd, hp.append t⟩)
    (fun _ _ _ o ⟨hi, hd, hp⟩ => ⟨hIq _ o hi, hd, hp.set_lt (by omega) o⟩)
    (fun _ _ e ⟨hi, hd, hp⟩ => ⟨hIe _ e hi, hd, hp⟩)
    ⟨hI0, by simp, by simp [RunsAtF]⟩
    (by
      intro i hi vs s v ⟨hIs, hall, hp⟩ hus hlt hv
      obtain ⟨v', s', hy, he, hf, ⟨t, ht⟩, hI', hg⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, he, hf, ⟨t, ht⟩, ?_⟩
      by_cases hvt : v'.truthy = true
      · simp only [hvt, ite_true]
        rw [hvt] at hg
        refine ⟨hI', take_all_succ hi hall hg.symm, ?_⟩
        rw [ht, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
        exact (hp.snoc hv).append t
      · simp only [hvt, Bool.false_eq_true, ite_false]
        have hsel : sel rs[i] = false := by rw [← hg]; simpa using hvt
        refine ⟨hI', ?_, ?_⟩
        · cases hA : rs.all sel
          · rfl
          · have := List.all_eq_true.1 hA rs[i] (List.getElem_mem hi)
            rw [hsel] at this; exact absurd this (by decide)
        · rw [takeWhile_eq_take_of (Nat.le_of_lt hi) hall (fun _ => hsel), ht]
          exact hp.append t)
    with ⟨s', hrun, hu, vs, e, F, -, hva, hI, hall, hR⟩ | ⟨vs, s', hrun, he, hva, hu, hI, hall, hR⟩
  · left
    rw [List.take_of_length_le (Nat.le_refl _)] at hall hR
    exact ⟨hall, s', hrun, hu, vs, e, F, hva, by simpa using hR, hI⟩
  · right
    exact ⟨hall, vs, s', hrun, he, hI, hva, hR, hu⟩

end SpinelSem
