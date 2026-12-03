import SpinelSem.ChunkKeyWhileLemmas

/-!
# 段階73: `chunk` のブロックが `_` で始まるほかの Symbol を返したときの RuntimeError

docs/decisions/2026-12-03-chunk-reserved-key.md。CRuby の `chunk`（enum.c の `chunk_ii`）は、ブロックの値（キー）が
`:_alone`・`:_separator` 以外の `_` で始まる Symbol なら RuntimeError（`symbols beginning with an underscore are reserved`）を
起こす。意味論（`enumChunkPE`）は段階50 からこの手順どおりだが、段階70〜72 の一般の仕様はキーを `ChunkKey`（予約された
Symbol を含まない）に限っていた。ここでは

- `ReservedSym`: 予約された Symbol の名前（`_` で始まり、`_alone`・`_separator` でない）
- `ChunkErrW`: 区切りを `n` 個ブロックに渡したあと、決まった失敗 `E` で止まる形（`ChunkYieldsW` の失敗版）
- `arr_chunk_p_errK`: 中心の繰り返し（`%chunk_p`）の一般の仕様。先頭の `ks.length` 個のキーが `ChunkKey` で、次のキーが
  予約された Symbol なら、それまでに閉じた区切り（`chunkAccK (ks.zip ys)).2`）を順にブロックに渡したあと
  `chunkReservedError` で止まる。ためている途中の区切りは渡さない
- `%chunk_y`・Enumerator の `%each_pack`・`each`・`map` まで同じように広げる（`enumr_chunk_each_errK`・`enumr_chunk_map_errK`）
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-- 予約された Symbol の名前: `_` で始まり、`_alone`・`_separator` でないもの（`chunk` のキーにすると RuntimeError）。 -/
def ReservedSym (s : String) : Prop := s.toList.head? = some '_' ∧ s ≠ "_alone" ∧ s ≠ "_separator"

/-- `chunk` のキーが予約された Symbol のときの例外（enum.c の `chunk_ii` の `rb_raise(rb_eRuntimeError, ...)`）。 -/
def chunkReservedError : Error := .exc "RuntimeError" "symbols beginning with an underscore are reserved"

/-- 予約された Symbol の名前の先頭は `_`。 -/
theorem reservedSym_index {s : String} (hs : ReservedSym s) (mode : IntMode) :
    evalBinOp mode .eq (strIndex s 0) (.str "_") = .ok (.bool true) := by
  obtain ⟨h1, -, -⟩ := hs
  unfold strIndex
  cases hl : s.toList with
  | nil => simp [hl] at h1
  | cons ch rest =>
    have hc : ch = '_' := by simpa [hl] using h1
    subst hc
    simp [evalBinOp, Value.isObj]

/-- **区切りを渡したあと決まった失敗で止まる形**（`ChunkYieldsW` の失敗版）: ブロック `y` が `i` 番目（`i < n`）の値を受けて
成功し続けるなら、`run y st` は `n` 個を渡したあと失敗 `E` で止まる。止まったときの状態は、ローカル変数と呼び出し元の
変数の積み（`env`・`frames`）を除いて `J n` を満たす（例外で抜けると、途中の呼び出しが `frames` を戻すため）。 -/
def ChunkErrW (W : Nat → Prop) (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat)
    (R : Nat → Heap → Value → Prop) (E : Error) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop), P st → HeapUpd W h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R i s.heap v →
      ∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') →
    ∃ s', run y st = (.error E, s') ∧ HeapUpd W h s'.heap ∧ ∃ (e : Env) (F : List Env), J n { s' with env := e, frames := F }

/-- 渡す値についての性質 `R'` が `R` より強ければ、`R'` の `ChunkErrW` から `R` の `ChunkErrW` が従う。 -/
theorem ChunkErrW.mono_R {W : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R R' : Nat → Heap → Value → Prop} {E : Error} (hRR : ∀ i H v, R' i H v → R i H v) (hw : ChunkErrW W run P h n R' E) :
    ChunkErrW W run P h n R E := by
  intro y st J hP hst hJe hJh hJ0 hy
  exact hw y st J hP hst hJe hJh hJ0 (fun i hi s v hJ hs hR => hy i hi s v hJ hs (hRR i s.heap v hR))

/-- 先頭 `i` 個で閉じた区切りは、全体で閉じた区切りの先頭にある。 -/
theorem chunkAccK_take_acc_prefix (kxs : List (Value × Value)) (i : Nat) :
    ∃ more, (chunkAccK kxs).2 = (chunkAccK (kxs.take i)).2 ++ more := by
  obtain ⟨m, hm⟩ := foldl_chunkStepK_acc (kxs.drop i) (chunkAccK (kxs.take i))
  refine ⟨m, ?_⟩
  have : chunkAccK kxs = (kxs.drop i).foldl chunkStepK (chunkAccK (kxs.take i)) := by
    simp only [chunkAccK]; rw [← List.foldl_append, List.take_append_drop]
  rw [this, hm]

/-- 閉じた区切り（`chunkRunsK` の先頭）の番号なら、`chunkRunsK` で言った `runRF` は閉じた区切りで言える。 -/
theorem runRF_done {lo : Nat} {kxs : List (Value × Value)} {i : Nat} {H : Heap} {v : Value}
    (h : runRF lo (chunkRunsK kxs) i H v) (hi : i < (chunkAccK kxs).2.length) : runRF lo (chunkAccK kxs).2 i H v := by
  unfold runRF at h ⊢
  obtain ⟨hi0, q, r, h1, h2, h3, h4, h5⟩ := h
  have he : (chunkRunsK kxs)[i]'hi0 = (chunkAccK kxs).2[i] := by
    simp [chunkRunsK, List.getElem_append_left hi]
  rw [he] at h4 h5
  exact ⟨hi, q, r, h1, h2, h3, h4, h5⟩

/-- **`%chunk_p` が予約された Symbol のキーで止まる**: 番地 `b` の配列 `ys` の先頭の `ks.length` 個のキー（Proc の値）が
`ChunkKey` で、次の要素のキーが予約された Symbol `:r` なら、それまでに閉じた区切り（`(chunkAccK (ks.zip ys)).2`）を順に
ブロックに渡したあと、`chunkReservedError` で止まる。後ろの要素のキーは求めない。 -/
theorem arr_chunk_p_errK {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value} {r : String}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r) :
    ChunkErrW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) chunkReservedError := by
  intro y st J _ hst hJe hJh hJ0 hy
  obtain ⟨h1, h2, h3⟩ := hms
  dsimp only
  rw [table_succ]
  simp only [blockName, methodKey, chunkPName, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrChunkP, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumChunkPE, enumSeqs, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumProcCallE, symIsE, enumPushE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B { c with blk := some y }
      { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b), (cmpA, Value.ref "Proc" p)],
        out := st.out, heap := st.heap, frames := st.frames } = (.error chunkReservedError, S) ∧
      HeapUpd W h S.heap ∧ J (chunkAccK (ks.zip ys)).2.length S := by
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
    let Q : Error → St → Prop := fun e s => e = chunkReservedError ∧ HeapUpd W h s.heap ∧ J (chunkAccK kxs).2.length s
    have hstep : ∀ i (hi : i < ys.length) s, I i s →
        (∃ v s', BK.run [ys[i]] { c with blk := some y } s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [ys[i]] { c with blk := some y } s = (.error e, s') ∧ Q e s') := by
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
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hext, ?_⟩
        have htk : kxs.take ks.length = kxs := List.take_of_length_le (by simp [kxs]; omega)
        rw [htk] at hJs
        have := hJe _ _ (restoreVars s.env ["%x", "%y", "%c"] ((s.env.set "%x" ys[ks.length]).set "%y" (Value.sym r)))
          (hJh _ _ t hJs)
        simpa [← hH] using this
      left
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
              obtain ⟨v3, s3, hy3, he3, hu3, hJ3⟩ := hy acc.length hltA _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) (runRF_done hR hltA)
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
            obtain ⟨v3, s3, hy3, he3, hu3, hJ3⟩ := hy acc.length hltA _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) (runRF_done hR hltA)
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
          obtain ⟨v3, s3, hy3, he3, hu3, hJ3⟩ := hy acc.length hltA _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) (runRF_done hR hltA)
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
          obtain ⟨v3, s3, hy3, he3, hu3, hJ3⟩ := hy acc.length hltA _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) (runRF_done hR hltA)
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
          obtain ⟨v5, s5, hy5, he5, hu5, hJ5⟩ := hy (acc.length + 1) hltA2 _ _ hJ4 (hext3.trans (HeapUpd.append _ _ _)) (runRF_done hR2 hltA2)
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
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => hI.2.1) hstep hfuel h0 with ⟨s', -, hI⟩ | ⟨e, s', hloop, he, hQ⟩
    · exact absurd hI.1 (by omega)
    · subst he
      simp only [Block.run] at hloop ⊢
      rw [hloop]
      simp [bindO, brkResult, chunkReservedError]
      exact hQ
  obtain ⟨S, hS, hSh, hSJ⟩ := key
  rw [hS]
  refine ⟨S, by simp [chunkReservedError], hSh, S.env, S.frames, by simpa using hSJ⟩

/-! ### 受け渡しの段（`%chunk_y`・`%each_pack`・`each`） -/

/-- **受け渡しの段（失敗で止まる形）**: `chunkYieldsW_fwd` の `ChunkErrW` 版。中が例外で止まれば、受け渡しの呼び出し
（`callBlockO`）は積んだ変数を戻して（`excFix`）同じ例外で止まる。 -/
theorem chunkErrW_fwd {W : Nat → Prop} {inner : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} {cl m : String} {rv : Value}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkErrW W inner (fun _ => True) h n R (.exc cl m rv)) (call : Callee) (c0 : Ctx) :
    ChunkErrW W (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R (.exc cl m rv) := by
  intro Y st J ⟨hm, hx, hls⟩ hst hJe hJh hJ0 hY
  let E0 := st.env
  let J' : Nat → St → Prop := fun i s => ∃ F, s.frames = E0 :: F ∧ J i { s with frames := F }
  obtain ⟨s', hrun, hh', e, F', F, hF, hJn⟩ := hin
    (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))
    { st with frames := E0 :: st.frames } J' trivial hst
    (fun i s e ⟨F, hF, hJ⟩ => ⟨F, hF, hJe _ _ e hJ⟩)
    (fun i s t ⟨F, hF, hJ⟩ => ⟨F, hF, hJh _ _ t hJ⟩)
    ⟨st.frames, rfl, by simpa using hJ0⟩ (by
      intro i hi s v ⟨F, hF, hJs⟩ hext hR
      have hm1 : List.lookup blockMarker (E0.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hJ1 : J i { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      obtain ⟨v', s2, hY2, he2, ht2, hJ2⟩ := hY i hi _ v hJ1 hext hR
      refine ⟨v', { s2 with env := s.env, frames := E0 :: s2.frames }, ?_, rfl, ht2, s2.frames, rfl, ?_⟩
      · rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, Env.lookup_set_self,
          yieldM, yieldO, hm1, hY2]
        simp at he2
        rw [he2, hrs _ _ hx hls]
      · simpa using hJe _ _ s.env hJ2)
  refine ⟨excFix (popFrameSt st) (.exc cl m rv) s', ?_, hh', e, F, ?_⟩
  · simp only [callBlockO]
    erw [hrun]
  · simpa [popFrameSt] using hJn

/-- 組の配列 `[xs, pr]` の `%chunk_y`（予約された Symbol のキーで止まる形）。 -/
theorem arr_chunk_y_errK {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value} {r : String}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&") (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r) :
    ChunkErrW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) chunkReservedError := by
  intro Y st J _ hst hJe hJh hJ0 hY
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
  have hin := arr_chunk_p_errK (k := k) hms2 hbW ha hj hfuel hkey hkeyr hck hr
  have hfw := chunkErrW_fwd (ls := [enumX]) (fun E v hx _ => restore_x_set hx v) hin (table ms (k + 2))
    { c with blk := some Y }
  obtain ⟨s', hr', hh', e, F, hJn⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Array" w)] st.out
    st.heap st.frames) J ⟨rfl, rfl, by simp [enumX]⟩ hst hJe hJh (by simpa using hJe _ _ _ hJ0) hY
  dsimp only [blockM] at hr' ⊢
  simp only [denote] at hr'
  rw [hr']
  exact ⟨s', by simp [chunkReservedError], hh', e, F, hJn⟩

/-- `chunk` の Enumerator の `%each_pack`（Enumerable の本体が呼ぶ `each`）が、予約された Symbol のキーで止まる。 -/
theorem enumr_chunk_pack_errK {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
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
    ChunkErrW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) chunkReservedError := by
  intro Y st J _ hst hJe hJh hJ0 hY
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
  have hin := arr_chunk_y_errK (k := k) (c := c) hms1 hms2 hwW hbW hw ha hj hfuel hkey hkeyr hck hr
  have hfw := chunkErrW_fwd (ls := [enumX, enumY]) (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    hin (table ms (k + 3)) { c with blk := some Y }
  obtain ⟨s', hr', hh', e, F, hJn⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Enumerator" a)] st.out
    st.heap st.frames) J ⟨rfl, rfl, by simp [enumX, enumY]⟩ hst hJe hJh (by simpa using hJe _ _ _ hJ0) hY
  dsimp only [blockM] at hr' ⊢
  simp only [denote] at hr'
  dsimp only [chunkYName] at hr'
  rw [hr']
  exact ⟨s', by simp [chunkReservedError], hh', e, F, hJn⟩

/-- **`chunk` の Enumerator の `each` が予約された Symbol のキーで止まる**: 番地 `a` の Enumerator が組の配列 `[xs, pr]`（番地 `w`）の
`%chunk_y` を覚えていて、`xs` の先頭の `ks.length` 個のキーが `ChunkKey`、次のキーが予約された Symbol なら、`each` はそれまでに
閉じた区切り `[キー, 要素の配列]` を順にブロックに渡したあと、`chunkReservedError`（RuntimeError）で止まる。 -/
theorem enumr_chunk_each_errK {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {r : String}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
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
    ChunkErrW W (fun y s => table ms (k + 4) (blockName "Enumerator#each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) chunkReservedError := by
  intro Y st J _ hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms0
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEach]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE false) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hf' : fieldsGet st.heap a = some fs := hst.fieldsGet haW hf
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  have hcs : caseSelect c.mode (Value.sym "%chunk_y") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 19 := by
    cases c.mode <;> rfl
  simp only [caseM, hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE false)) _ 19 (by decide)]
  simp [enumrKinds, enumrCallE, enumrValueKinds, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_array_enum _ _ (by decide)]
  have hin := arr_chunk_y_errK (k := k) (c := c) hms1 hms2 hwW hbW hw ha hj hfuel hkey hkeyr hck hr
  have hfw := chunkErrW_fwd (ls := [enumX, enumY]) (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    hin (table ms (k + 3)) { c with blk := some Y }
  obtain ⟨s', hr', hh', e, F, hJn⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Enumerator" a)] st.out
    st.heap st.frames) J ⟨rfl, rfl, by simp [enumX, enumY]⟩ hst hJe hJh (by simpa using hJe _ _ _ hJ0) hY
  dsimp only [blockM] at hr' ⊢
  simp only [denote] at hr'
  dsimp only [chunkYName] at hr'
  rw [hr']
  exact ⟨s', by simp [chunkReservedError], hh', e, F, hJn⟩

/-! ### Enumerator の `map` -/

/-- ブロックを渡した呼び出しが例外で止まれば、積んだ変数を戻して（`excFix`）同じ例外で止まる。 -/
theorem callBlockO_exc {inv : St → Outcome Value} {st s : St} {cl m : String} {rv : Value}
    (h : inv { st with frames := st.env :: st.frames } = (.error (.exc cl m rv), s)) :
    callBlockO inv st = (.error (.exc cl m rv), excFix (popFrameSt st) (.exc cl m rv) s) := by
  simp [callBlockO, h]

/-- **Enumerator の `map` が止まる形**（`enumr_map_yieldsW` の失敗版）: `%each_pack` が `n` 個を渡したあと例外で止まれば、
`map` も同じ例外で止まる。止まったときの状態は、`env`・`frames` を除いて `J n` を満たす（`vs` はそれまでに集めた値）。 -/
theorem enumr_map_errW {ms : Methods} {k a n : Nat} {cl m : String} {rv : Value} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#map&")
    (hpack : ChunkErrW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl m rv), s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ ∃ (vs : List Value) (e : Env) (F : List Env), J n vs { s' with env := e, frames := F } := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrMapBody.hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrMap]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod, hpr, withHomeO_false]
  simp [enumrMapBody, enumNeedBlockE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO, enumPushE,
    Methods.find?, MethodDef.optOk, MethodDef.withDefaults, defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, withHomeO,
    selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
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
  obtain ⟨s', hrun, hu, e, F', E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ := hpack
    (yieldBlkO [enumX] [enumX, enumY, cmpVar] ((do
      let __do_lift ← var "%r"
      let __do_lift_1 ← denoteArgs (table ms (k + 4)) [Expr.yield [Expr.var enumX]]
      dispatch (table ms (k + 4)) __do_lift "<<" __do_lift_1 : RubyM Value) { c with blk := some Y }))
    (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) J' trivial (HeapUpd.refl _ _)
    (fun i s e ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ => ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJe _ _ _ e hJ⟩)
    (fun i s t ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ =>
      ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, arrGet_append_list h7 t, hJh _ _ _ t hJ⟩)
    hJ'0 (by
      intro i hi s v ⟨E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJs⟩ hus hR
      have hus' : HeapUpd (fun j => st.heap.length ≤ j) st.heap s.heap :=
        HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hus)
      have hJ1 : J i vs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs
      obtain ⟨v', s2, hY2, he2, ⟨t, ht⟩, hJ2⟩ := hY i hi vs _ v hJ1 hus' (arrGet_lt hva) hR
      have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" q := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
      have hq2 : arrGet s2.heap q = some vs := by rw [ht]; exact arrGet_append_list hva _
      have hql : q < s2.heap.length := arrGet_lt hq2
      have hpush : arraySendO c.mode q "<<" [v'] s2 =
          (.ok (.ref "Array" q), { s2 with heap := s2.heap.set q (.arr (vs ++ [v'])) }) := by
        simp [arraySendO, hq2, St.setHeap]
      refine ⟨.ref "Array" q, St.mk s.env s2.out (s2.heap.set q (.arr (vs ++ [v'])))
        (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
      · rw [yieldBlkO_cons hF]
        simp at he2
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
          yieldM, yieldO, hm1, hY2, dispatch_array, hpush, he2]
      · rw [ht]
        exact (HeapUpd.append _ _ _).trans (HeapUpd.set (W := (· = st.heap.length)) rfl _)
      · refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs ++ [v'], rfl, ?_, ?_, ?_, ?_, ?_,
          by simp [hvl], arrGet_set_self hql _, ?_⟩
        all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
        · simp [lookup_set_ne, hr]
        · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
        · simp
        · simp
        · simp
        · have := hJe _ _ _ s.env (hJq _ _ _ (.arr (vs ++ [v'])) hJ2)
          simpa using this)
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
  erw [hcb]
  simp only [excFix_exc]
  refine ⟨_, rfl, ?_, vs, e, F, by simpa [popFrameSt] using hJn⟩
  exact heapUpd_alloc_mono hu

/-- **`chunk` の Enumerator の `map` が予約された Symbol のキーで止まる**: `xs.chunk { |x| key }.map { |k, v| ... }` は、
`xs` の先頭の `ks.length` 個のキーが `ChunkKey` で、次のキーが予約された Symbol なら、それまでに閉じた区切り
`[キー, 要素の配列]` を順にブロックに渡したあと、`chunkReservedError`（RuntimeError）で止まる。 -/
theorem enumr_chunk_map_errK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {r : String}
    (hms : NoDef ms "Enumerator#map&")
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
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (chunkAccK (ks.zip ys)).2.length) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runR (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error chunkReservedError, s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (vs : List Value) (e : Env) (F : List Env), J (chunkAccK (ks.zip ys)).2.length vs { s' with env := e, frames := F } := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have hpack := ChunkErrW.mono_R (fun _ _ _ h => runRF_runR h) (enumr_chunk_pack_errK (W := (· = h.length)) (k := k) (c := c)
    hms0 hms1 hms2 (by omega) (by omega) (by omega) (fieldsGet_append_list hf _) hrecv hmeth (arrGet_append_list hw _)
    (arrGet_append_list ha _) hj hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (heapUpd_alloc_mono hu))
    (fun k' c' s hm hu => hkeyr k' c' s hm (heapUpd_alloc_mono hu)) hck hr)
  exact enumr_map_errW hms hpack Y st J hst hJe hJh hJq hJ0 hY

end SpinelSem
