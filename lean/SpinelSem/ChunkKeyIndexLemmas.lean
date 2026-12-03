import SpinelSem.ChunkReservedLemmas
import SpinelSem.ChunkKeyWhileLemmas

/-!
# 段階74: キーつき `chunk` の Enumerator の `each_with_index`・`filter_map` と、予約された Symbol のキーの例外を `to_a`・`select`・`filter_map`・`partition` へ

docs/decisions/2026-12-03-chunk-key-index.md。

- `enumr_each_with_index_yields`: **Enumerator の `each_with_index` の一般の仕様**。`%each_pack` が値を順に渡すなら（`ChunkYields`）、
  `each_with_index { |v, i| ... }` は `i` 番目の値と添字 `i` をブロックに渡す。覚えたメソッドが値を使うもの（`map` など。
  `enumrValueKinds`）でないことを前提にする
- `enumr_chunk_each_with_indexK`・`enumr_chunk_filter_mapK`: キーが `ChunkKey`（段階70）の `chunk` の Enumerator の場合
- `enumr_to_a_errW`・`enumr_select_errW`・`enumr_filter_map_errW`・`enumr_partition_errW`: 段階73 の `enumr_map_errW` と同じ形の、
  `%each_pack` が途中で例外で止まるとき（`ChunkErrW`）の一般の仕様
- `enumr_chunk_to_a_errK`・`enumr_chunk_select_errK`・`enumr_chunk_filter_map_errK`・`enumr_chunk_partition_errK`:
  予約された Symbol のキーで止まる `chunk` の Enumerator の場合
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-! ## Enumerator の `each_with_index` -/

theorem builtinEnumTarget_enumrEachWithIndex :
    builtinEnumTarget? "Enumerator#each_with_index&" = some (enumMethod "Enumerator" "each_with_index" [] []
      (.caseWhen (.ivar enumrMeth) [enumrValueKinds.map CasePat.sym]
        [outOfModelE "Enumerator#each_with_index on a method that uses the block value", enumrWithIndexE (.int 0)]), true) := by
  with_unfolding_all rfl

theorem enumr_each_with_index_yields {ms : Methods} {k a n : Nat} {fs : List (String × Value)} {sm : String} {c : Ctx} {h : Heap}
    {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#each_with_index&")
    (hf : fieldsGet h a = some fs) (hmeth : Env.lookup fs enumrMeth = .sym sm)
    (hcs : patsMatch c.mode (.sym sm) (enumrValueKinds.map CasePat.sym) = .ok false)
    (hmode : c.mode = .cruby ∨ n < 9223372036854775807)
    (hpack : ChunkYields (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) h n R)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → (∃ t, s.heap = h ++ t) → R i s.heap v →
      ∃ v' s', Y [v, .int i] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok r, s') ∧ s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J n s' := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hfits := fits_of_n hmode
  have hf0 : Fits c.mode 0 := by have := hfits 0 (by omega); simpa using this
  have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  have hpr : (Expr.caseWhen (.ivar enumrMeth) [enumrValueKinds.map CasePat.sym]
        [outOfModelE "Enumerator#each_with_index on a method that uses the block value", enumrWithIndexE (.int 0)]).hasProcRet = false := by
    decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEachWithIndex]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  simp only [hpr, withHomeO_false]
  obtain ⟨t0, ht0⟩ := hst
  have hf' : fieldsGet st.heap a = some fs := by rw [ht0]; exact fieldsGet_append_list hf _
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  simp only [hcs]
  simp [pickM, denoteList, enumrWithIndexE, denote, rubym, liftE, Env.set, enumI, blockGivenM, blockMarker, List.lookup, lit_run hf0,
    selfVal, evalSelf, denoteArgs_nil, bindO, catchRetO, selfKey]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  let E1 : Env := [("%i", Value.int 0), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F, s.frames = E :: F ∧
    List.lookup "%i" E = some (.int i) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧ J i { s with frames := F }
  have hJ'0 : J' 0 (St.mk E1 st.out st.heap (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have := hJe _ _ E1 hJ0
    simpa using this
  obtain ⟨r, s', hrun, he', ⟨t1, ht1⟩, E, F, hF, hI, hm, hx, hy, hc, hJn⟩ := hpack YB
    (St.mk E1 st.out st.heap (E1 :: st.frames)) J' trivial ⟨t0, ht0⟩
    (fun i s e ⟨E, F, hF, h1, h2, h3, h4, h5, hJ⟩ => ⟨E, F, hF, h1, h2, h3, h4, h5, hJe _ _ e hJ⟩)
    (fun i s t ⟨E, F, hF, h1, h2, h3, h4, h5, hJ⟩ => ⟨E, F, hF, h1, h2, h3, h4, h5, hJh _ _ t hJ⟩)
    hJ'0 (by
      intro i hi s v ⟨E, F, hF, hI, hm, hx, hy, hc, hJs⟩ hus hR
      subst hYB
      have hJ1 : J i { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      obtain ⟨v', s2, hY2, he2, ⟨t, ht⟩, hJ2⟩ := hY i hi _ v hJ1 hus hR
      have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hI1 : (E.set "%x" v).lookup "%i" = .int i := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hI)]
      have hI2 : ((E.set "%x" v).set "%y" v').lookup "%i" = .int i := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hI)]
      have hfi : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
      simp at he2
      refine ⟨v', St.mk s.env s2.out s2.heap
        (restoreVars E [enumX, enumY, cmpVar] (((E.set "%x" v).set "%y" v').set "%i" (.int (i + 1))) :: s2.frames),
        ?_, rfl, ⟨t, ht⟩, ?_⟩
      · rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hI1, hI2,
          yieldM, yieldO, hm1, hY2, he2, Env.lookup_set_self, assign_run, binop, binopO, lit_run hf1,
          evalBinOp_add hfi, liftE]
      · refine ⟨restoreVars E [enumX, enumY, cmpVar] (((E.set "%x" v).set "%y" v').set "%i" (.int (i + 1))), s2.frames,
          rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
        · simp [lookup_set_self]
        · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
        · simp
        · simp
        · simp
        · have := hJe _ _ s.env hJ2
          simpa using this)
  have hcb := callBlockO_ok (st := St.mk E1 st.out st.heap st.frames) hrun hF
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hcb]
  refine ⟨r, _, rfl, rfl, ⟨t1, ht1⟩, ?_⟩
  have := hJe _ _ st.env hJn
  simpa using this

/-! ### 区切りの数 -/

theorem length_le_flatten_of_ne_nil {α β : Type} :
    ∀ (l : List (α × List β)), (∀ r ∈ l, r.2 ≠ []) → l.length ≤ (l.map (·.2)).flatten.length
  | [], _ => by simp
  | r :: l, h => by
    have h1 : r.2 ≠ [] := h r (by simp)
    have := length_le_flatten_of_ne_nil l (fun x hx => h x (by simp [hx]))
    have h2 : 0 < r.2.length := List.length_pos_iff.2 h1
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    omega

/-- **区切りの数は要素の数以下**。 -/
theorem chunkRunsK_length_le (kxs : List (Value × Value)) : (chunkRunsK kxs).length ≤ kxs.length := by
  have h := length_le_flatten_of_ne_nil _ (chunkRunsK_ne_nil kxs)
  rw [chunkRunsK_flatten] at h
  have : ((kxs.filter (fun kx => !decide (DropKey kx.1))).map (·.2)).length ≤ kxs.length := by
    simp only [List.length_map]; exact List.length_filter_le _ _
  omega

/-- **`chunk` の Enumerator の `each_with_index`（キーに `ChunkKey` を許す形）**: `xs.chunk { |x| key }.each_with_index { |(k, v), i| ... }`
は、区切り `[キー, 要素の配列]`（`chunkRunsK`）を、0 から数えた添字 `i` と一緒に順にブロックに渡す。Spinel のモードでは要素の数が
`2^63 - 1` より小さいことを前提にする（添字を1ずつ足すため）。 -/
theorem enumr_chunk_each_with_indexK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms : NoDef ms "Enumerator#each_with_index&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < (chunkRunsK (ks.zip ys)).length) s v, J i s → (∃ t, s.heap = h ++ t) →
      runR (chunkRunsK (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v, .int i] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok r, s') ∧ s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J (chunkRunsK (ks.zip ys)).length s' := by
  have hpack := chunkYields_of_W (enumr_chunk_pack_yieldsWK (W := fun _ => False) (k := k) (c := c) hms0 hms1 hms2
    (by simp) (by simp) (by simp) hf hrecv hmeth hw ha hlen hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (heapUpd_false_iff.1 hu)) hck)
  have hn : (chunkRunsK (ks.zip ys)).length ≤ ys.length := by
    have := chunkRunsK_length_le (ks.zip ys); simp [List.length_zip, hlen] at this; omega
  exact enumr_each_with_index_yields hms hf hmeth (by cases c.mode <;> rfl)
    (by rcases hmode with hm | hm; exact .inl hm; exact .inr (by omega)) hpack Y st J hst hJe hJh hJ0 hY

/-! ## `filter_map` -/

/-- 段階70 の形（キーに `ChunkKey` を許す）の `enumr_chunk_filter_map`（段階65）: 区切り `[キー, 要素の配列]`（`chunkRunsK`）を
順にブロックに渡し、ブロックの値のうち truthy なものを集めた新しい配列を返す。 -/
theorem enumr_chunk_filter_mapK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms : NoDef ms "Enumerator#filter_map&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (chunkRunsK (ks.zip ys)).length) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkRunsK (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs ++ [v'] else vs) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#filter_map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length ≤ (chunkRunsK (ks.zip ys)).length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J (chunkRunsK (ks.zip ys)).length vs s' :=
  enumr_filter_map_yieldsW hms (enumr_chunk_packK (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hck)
    Y st J hst hJe hJh hJq hJ0 hY

/-! ## 途中で例外で止まる `%each_pack`（`ChunkErrW`）の `to_a`・`select`・`filter_map`・`partition` -/

/-- **Enumerator の `to_a`・`entries` が止まる形**（`enumr_to_a_yieldsW` の失敗版）: `%each_pack` が `n` 個を渡したあと例外で
止まれば、`to_a` も同じ例外で止まる。止まったときの状態は、`env`・`frames` を除いて `J n vs` を満たす（`vs` はそれまでに集めた値）。 -/
theorem enumr_to_a_errW {ms : Methods} {k a n : Nat} {f cl m : String} {rv : Value} {c : Ctx} {h : Heap}
    {R : Nat → Heap → Value → Prop}
    (htgt : builtinEnumTarget? ("Enumerator#" ++ f) = some (enumMethod "Enumerator" f [] [] enumrToABody, false))
    (hms : NoDef ms ("Enumerator#" ++ f)) (hpc : ¬ ("Enumerator#" ++ f) = procCallName)
    (hpack : ChunkErrW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv))
    (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hstep : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v → J (i + 1) (vs ++ [v]) s) :
    ∃ s', table ms (k + 5) ("Enumerator#" ++ f) [.ref "Enumerator" a] c st = (.error (.exc cl m rv), s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (vs : List Value) (e : Env) (F : List Env), vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
        J n vs { s' with env := e, frames := F } := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrToABody.hasProcRet = false := by decide
  rw [table_succ]
  simp [invokeO, h1, h2, h3, hpc, htgt]
  simp only [invokeBuiltinO, invokeDefO, enumMethod, hpr, withHomeO_false]
  simp [enumrToABody, denote, selfKey, List.lookup, rubym, arrLit, allocO, enumPushE,
    Methods.find?, MethodDef.optOk, MethodDef.withDefaults, defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, withHomeO,
    selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" q), ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F vs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    vs.length = i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := F }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  obtain ⟨s', hrun, hu, e, F', E, F, vs, hF, hr, hx, hy, hc, hvl, hva, hJn⟩ := hpack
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
      have hJ2 : J (i + 1) (vs ++ [v]) { s with frames := F } := hstep i hi vs _ v hJs hus' (arrGet_lt hva) hR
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
  have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hcb]
  simp only [excFix_exc]
  refine ⟨_, rfl, heapUpd_alloc_mono hu, vs, hvl, by simpa [popFrameSt] using hva, e, F, by simpa [popFrameSt] using hJn⟩

/-- **Enumerator の `select`・`filter`・`find_all` が止まる形**（`enumr_select_yieldsW` の失敗版）。 -/
theorem enumr_select_errW {ms : Methods} {k a n : Nat} {f cl m : String} {rv : Value} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
    (hpack : ChunkErrW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs ++ [v] else vs) s') :
    ∃ s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl m rv), s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ ∃ (vs : List Value) (e : Env) (F : List Env), J n vs { s' with env := e, frames := F } := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : (enumrSelBody f).hasProcRet = false := by
    simp [enumrSelBody, enumNeedBlockE, outOfModelE, enumPushE, Expr.hasProcRet, Expr.hasProcRetList]
  rw [table_succ]
  simp [invokeO, h1, h2, h3, hpc, htgt]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod, hpr, withHomeO_false]
  simp [enumrSelBody, enumNeedBlockE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO, enumPushE,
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
    vs.length ≤ i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := F }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  obtain ⟨s', hrun, hu, e, F', E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ := hpack
    (yieldBlkO [enumX] [enumX, enumY, cmpVar] ((denoteArgs (table ms (k + 4)) [Expr.var enumX] >>= fun x => do
        let __do_lift ← yieldM x
        if __do_lift.truthy = true then do
            let __do_lift ← var "%r"
            let __do_lift_1 ← denoteArgs (table ms (k + 4)) [Expr.var enumX]
            dispatch (table ms (k + 4)) __do_lift "<<" __do_lift_1
          else pure Value.nil : RubyM Value) { c with blk := some Y }))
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
        · rw [ht]
          exact (HeapUpd.append _ _ _).trans (HeapUpd.set (W := (· = st.heap.length)) rfl _)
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
          simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
            yieldM, yieldO, hm1, hY2, hv', he2]
        · rw [ht]; exact HeapUpd.append _ _ _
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
  have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hcb]
  simp only [excFix_exc]
  refine ⟨_, rfl, heapUpd_alloc_mono hu, vs, e, F, by simpa [popFrameSt] using hJn⟩

/-- **Enumerator の `filter_map` が止まる形**（`enumr_filter_map_yieldsW` の失敗版）。 -/
theorem enumr_filter_map_errW {ms : Methods} {k a n : Nat} {cl m : String} {rv : Value} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#filter_map&")
    (hpack : ChunkErrW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs ++ [v'] else vs) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#filter_map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl m rv), s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ ∃ (vs : List Value) (e : Env) (F : List Env), J n vs { s' with env := e, frames := F } := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrFilterMapBody.hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrFilterMap]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod, hpr, withHomeO_false]
  simp [enumrFilterMapBody, enumNeedBlockE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    enumPushE, Methods.find?, MethodDef.optOk, MethodDef.withDefaults, defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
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
  obtain ⟨s', hrun, hu, e, F', E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ := hpack
    (yieldBlkO [enumX] [enumX, enumY, cmpVar] ((do
        let __do_lift ← denoteArgs (table ms (k + 4)) [Expr.var enumX] >>= yieldM
        let __do_lift ← assign "%y" __do_lift
        let __do_lift ← var "%y"
        if __do_lift.truthy = true then do
            let __do_lift ← var "%r"
            let __do_lift_1 ← denoteArgs (table ms (k + 4)) [Expr.var enumY]
            dispatch (table ms (k + 4)) __do_lift "<<" __do_lift_1
          else pure Value.nil : RubyM Value) { c with blk := some Y }))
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
      have hr1 : ((E.set "%x" v).set "%y" v').lookup "%r" = .ref "Array" q := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr)]
      have hq2 : arrGet s2.heap q = some vs := by rw [ht]; exact arrGet_append_list hva _
      have hql : q < s2.heap.length := arrGet_lt hq2
      have hr0 : E.lookup "%r" = .ref "Array" q := Env.lookup_of_lookup hr
      simp at he2
      by_cases hv' : v'.truthy = true
      · have hpush : arraySendO c.mode q "<<" [v'] { s2 with env := (E.set "%x" v).set "%y" v' } =
            (.ok (.ref "Array" q), { s2 with env := (E.set "%x" v).set "%y" v', heap := s2.heap.set q (.arr (vs ++ [v'])) }) := by
          simp [arraySendO, hq2, St.setHeap]
        refine ⟨.ref "Array" q, St.mk s.env s2.out (s2.heap.set q (.arr (vs ++ [v'])))
          (restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" v).set "%y" v') :: s2.frames), ?_, rfl, ?_, ?_⟩
        · rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
            yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self, hr0, dispatch_array, hpush, assign_run]
        · rw [ht]
          exact (HeapUpd.append _ _ _).trans (HeapUpd.set (W := (· = st.heap.length)) rfl _)
        · simp only [hv', ite_true] at hJ2
          refine ⟨restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" v).set "%y" v'), s2.frames, vs ++ [v'], rfl, ?_, ?_, ?_,
            ?_, ?_, by simp; omega, arrGet_set_self hql _, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ _ s.env (hJq _ _ _ (.arr (vs ++ [v'])) hJ2)
            simpa using this
      · refine ⟨.nil, St.mk s.env s2.out s2.heap
          (restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" v).set "%y" v') :: s2.frames), ?_, rfl, ?_, ?_⟩
        · rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
            yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self, assign_run]
        · rw [ht]; exact HeapUpd.append _ _ _
        · simp only [hv'] at hJ2
          refine ⟨restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" v).set "%y" v'), s2.frames, vs, rfl, ?_, ?_, ?_, ?_, ?_,
            by omega, hq2, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ _ s.env hJ2
            simpa using this)
  have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hcb]
  simp only [excFix_exc]
  refine ⟨_, rfl, heapUpd_alloc_mono hu, vs, e, F, by simpa [popFrameSt] using hJn⟩

/-- **Enumerator の `partition` が止まる形**（`enumr_partition_yieldsW` の失敗版）。 -/
theorem enumr_partition_errW {ms : Methods} {k a n : Nat} {cl m : String} {rv : Value} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#partition&")
    (hpack : ChunkErrW (PartW h) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr [], .arr []]) n R (.exc cl m rv))
    (Y : Blk) (st : St) (J : Nat → List Value → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i ts fs s (e : Env), J i ts fs s → J i ts fs { s with env := e })
    (hJh : ∀ i ts fs s (t : Heap), J i ts fs s → J i ts fs { s with heap := s.heap ++ t })
    (hJq : ∀ i ts fs s j (o : HeapObj), PartW h j → J i ts fs s → J i ts fs { s with heap := s.heap.set j o })
    (hJ0 : J 0 [] [] st)
    (hY : ∀ i (_ : i < n) ts fs s v, J i ts fs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length + 1 < s.heap.length → R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then ts ++ [v] else ts) (if v'.truthy then fs else fs ++ [v]) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#partition") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl m rv), s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (ts fs : List Value) (e : Env) (F : List Env), J n ts fs { s' with env := e, frames := F } := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrPartitionBody.hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrPartition]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod, hpr, withHomeO_false]
  simp [enumrPartitionBody, enumNeedBlockE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    enumPushE, Methods.find?, MethodDef.optOk, MethodDef.withDefaults, defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, enumS, outOfModelE, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" (q + 1)), ("%s", Value.ref "Array" q), ("%block", Value.bool true),
    ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F ts fs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" (q + 1)) ∧ List.lookup "%s" E = some (.ref "Array" q) ∧
    List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    ts.length + fs.length = i ∧ arrGet s.heap (q + 1) = some ts ∧ arrGet s.heap q = some fs ∧
    J i ts fs { s with frames := F }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr [], HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], [], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [arrGet, q], by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ _ E1 (hJh _ _ _ _ [HeapObj.arr [], HeapObj.arr []] hJ0)
    simpa using this
  obtain ⟨s', hrun, hu, e, F', E, F, ts, fs, hF, hr, hs, hm, hx, hy, hc, hvl, hta, hfa, hJn⟩ := hpack YB
    (St.mk E1 st.out (st.heap ++ [HeapObj.arr [], HeapObj.arr []]) (E1 :: st.frames)) J' trivial (HeapUpd.refl _ _)
    (fun i s e ⟨E, F, ts, fs, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, hJ⟩ =>
      ⟨E, F, ts, fs, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, hJe _ _ _ _ e hJ⟩)
    (fun i s t ⟨E, F, ts, fs, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, hJ⟩ =>
      ⟨E, F, ts, fs, hF, h1, h2, h3, h4, h5, h6, h7, arrGet_append_list h8 t, arrGet_append_list h9 t, hJh _ _ _ _ t hJ⟩)
    hJ'0 (by
      intro i hi s v ⟨E, F, ts, fs, hF, hr, hs, hm, hx, hy, hc, hvl, hta, hfa, hJs⟩ hus hR
      subst hYB
      have hus' : HeapUpd (fun j => st.heap.length ≤ j) st.heap s.heap :=
        HeapUpd.mono (fun j (hj : PartW st.heap j) => by rcases hj with hj | hj <;> omega)
          ((HeapUpd.append _ _ _).trans hus)
      have hJ1 : J i ts fs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ _ hJs
      obtain ⟨v', s2, hY2, he2, ⟨t, ht⟩, hJ2⟩ := hY i hi ts fs _ v hJ1 hus' (arrGet_lt hta) hR
      have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" (q + 1) := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
      have hs1 : (E.set "%x" v).lookup "%s" = .ref "Array" q := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hs)]
      have ht2 : arrGet s2.heap (q + 1) = some ts := by rw [ht]; exact arrGet_append_list hta _
      have hf2 : arrGet s2.heap q = some fs := by rw [ht]; exact arrGet_append_list hfa _
      have htl : q + 1 < s2.heap.length := arrGet_lt ht2
      have hfl : q < s2.heap.length := arrGet_lt hf2
      simp at he2
      by_cases hv' : v'.truthy = true
      · have hpush : arraySendO c.mode (q + 1) "<<" [v] s2 =
            (.ok (.ref "Array" (q + 1)), { s2 with heap := s2.heap.set (q + 1) (.arr (ts ++ [v])) }) := by
          simp [arraySendO, ht2, St.setHeap]
        refine ⟨.ref "Array" (q + 1), St.mk s.env s2.out (s2.heap.set (q + 1) (.arr (ts ++ [v])))
          (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
        · rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
            yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self, dispatch_array, hpush]
        · rw [ht]
          exact (HeapUpd.append _ _ _).trans (HeapUpd.set (W := PartW st.heap) (Or.inr rfl) _)
        · simp only [hv', ite_true] at hJ2
          refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, ts ++ [v], fs, rfl, ?_, ?_, ?_, ?_, ?_,
            ?_, by simp; omega, arrGet_set_self htl _, by rw [arrGet_set_ne (by omega)]; exact hf2, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp [lookup_set_ne, hs]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ _ _ s.env (hJq _ _ _ _ (q + 1) (.arr (ts ++ [v])) (Or.inr rfl) hJ2)
            simpa using this
      · have hpush : arraySendO c.mode q "<<" [v] s2 =
            (.ok (.ref "Array" q), { s2 with heap := s2.heap.set q (.arr (fs ++ [v])) }) := by
          simp [arraySendO, hf2, St.setHeap]
        refine ⟨.ref "Array" q, St.mk s.env s2.out (s2.heap.set q (.arr (fs ++ [v])))
          (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
        · rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hs1,
            yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self, dispatch_array, hpush]
        · rw [ht]
          exact (HeapUpd.append _ _ _).trans (HeapUpd.set (W := PartW st.heap) (Or.inl rfl) _)
        · simp only [hv'] at hJ2
          refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, ts, fs ++ [v], rfl, ?_, ?_, ?_, ?_, ?_,
            ?_, by simp; omega, by rw [arrGet_set_ne (by omega)]; exact ht2, arrGet_set_self hfl _, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp [lookup_set_ne, hs]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ _ _ s.env (hJq _ _ _ _ q (.arr (fs ++ [v])) (Or.inl rfl) hJ2)
            simpa using this)
  have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr [], HeapObj.arr []]) st.frames) hrun
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hcb]
  simp [excFix_exc, bindO]
  refine ⟨?_, ts, fs, e, F, by simpa [popFrameSt] using hJn⟩
  simpa [popFrameSt] using
    HeapUpd.mono (fun j (hj : PartW st.heap j) => by rcases hj with hj | hj <;> omega) ((HeapUpd.append _ _ _).trans hu)

/-! ## 予約された Symbol のキーで止まる `chunk` の Enumerator の `to_a`・`select`・`filter_map`・`partition` -/

/-- `chunk` の Enumerator の `%each_pack` が、結果の配列（番地 `h.length`）を書き換えてよい形で、新しい番地に作った閉じた区切りを
渡したあと予約された Symbol のキーで止まる（`to_a`・`select`・`filter_map` が使う形）。 -/
theorem enumr_chunk_pack_errKF {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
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
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r)
    :
    ChunkErrW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) (chunkAccK (ks.zip ys)).2.length
      (runRF (h.length + 1) (chunkAccK (ks.zip ys)).2) chunkReservedError := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have := enumr_chunk_pack_errK (W := (· = h.length)) (k := k) (c := c)
    hms0 hms1 hms2 (by omega) (by omega) (by omega) (fieldsGet_append_list hf [HeapObj.arr []]) hrecv hmeth
    (arrGet_append_list hw _) (arrGet_append_list ha _) hj hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (heapUpd_alloc_mono hu))
    (fun k' c' s hm hu => hkeyr k' c' s hm (heapUpd_alloc_mono hu)) hck hr
  simpa using this

/-- **`chunk` の Enumerator の `to_a`・`entries` が予約された Symbol のキーで止まる**: `e = xs.chunk { |x| key }` の `e.to_a` は、
`xs` の先頭の `ks.length` 個のキーが `ChunkKey` で、次のキーが予約された Symbol なら、RuntimeError（`chunkReservedError`）で止まる。
出力は変わらず、止まるまでに結果の配列（番地 `h.length`）に集めたのは、それまでに閉じた区切り `(chunkAccK _).2`。 -/
theorem enumr_chunk_to_a_errK {ms : Methods} {k a w b p : Nat} {f : String} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {r : String}
    (htgt : builtinEnumTarget? ("Enumerator#" ++ f) = some (enumMethod "Enumerator" f [] [] enumrToABody, false))
    (hms : NoDef ms ("Enumerator#" ++ f)) (hpc : ¬ ("Enumerator#" ++ f) = procCallName)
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
    (st : St) (hst : st.heap = h) :
    ∃ s', table ms (k + 5) ("Enumerator#" ++ f) [.ref "Enumerator" a] c st = (.error chunkReservedError, s') ∧
      s'.out = st.out ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ vs, arrGet s'.heap h.length = some vs ∧ RunsAtF (h.length + 1) s'.heap vs (chunkAccK (ks.zip ys)).2 := by
  have hpack := enumr_chunk_pack_errKF (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey hkeyr hck hr
  obtain ⟨s', hrun, hu, vs, e, F, -, hva, ho, hR⟩ := enumr_to_a_errW htgt hms hpc hpack st
    (fun i vs s => s.out = st.out ∧ RunsAtF (h.length + 1) s.heap vs ((chunkAccK (ks.zip ys)).2.take i)) hst
    (fun _ _ _ _ h => h) (fun _ _ _ t ⟨ho, hr⟩ => ⟨ho, hr.append t⟩) (fun _ _ _ o ⟨ho, hr⟩ => ⟨ho, hr.set_lt (by omega) o⟩)
    ⟨rfl, by simp [RunsAtF]⟩ (fun i hi vs s v ⟨ho, hr⟩ _ _ hv => ⟨ho, by rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]; exact hr.snoc hv⟩)
  refine ⟨s', hrun, ho, hu, vs, hva, ?_⟩
  rwa [List.take_of_length_le (Nat.le_refl _)] at hR

/-- **`chunk` の Enumerator の `select`・`filter`・`find_all` が予約された Symbol のキーで止まる**: それまでに閉じた区切りを順に
ブロックに渡したあと、RuntimeError（`chunkReservedError`）で止まる。 -/
theorem enumr_chunk_select_errK {ms : Methods} {k a w b p : Nat} {f : String} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {r : String}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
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
      h.length < s.heap.length → runRF (h.length + 1) (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs ++ [v] else vs) s') :
    ∃ s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error chunkReservedError, s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (vs : List Value) (e : Env) (F : List Env), J (chunkAccK (ks.zip ys)).2.length vs { s' with env := e, frames := F } :=
  enumr_select_errW htgt hms hpc (enumr_chunk_pack_errKF (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey hkeyr hck hr)
    Y st J hst hJe hJh hJq hJ0 hY

/-- **`chunk` の Enumerator の `filter_map` が予約された Symbol のキーで止まる**。 -/
theorem enumr_chunk_filter_map_errK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {r : String}
    (hms : NoDef ms "Enumerator#filter_map&")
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
      h.length < s.heap.length → runRF (h.length + 1) (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs ++ [v'] else vs) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#filter_map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error chunkReservedError, s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (vs : List Value) (e : Env) (F : List Env), J (chunkAccK (ks.zip ys)).2.length vs { s' with env := e, frames := F } :=
  enumr_filter_map_errW hms (enumr_chunk_pack_errKF (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey hkeyr hck hr)
    Y st J hst hJe hJh hJq hJ0 hY

/-- **`chunk` の Enumerator の `partition` が予約された Symbol のキーで止まる**: それまでに閉じた区切りを順にブロックに渡して
2つの配列に分けたあと、RuntimeError（`chunkReservedError`）で止まる。 -/
theorem enumr_chunk_partition_errK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {r : String}
    (hms : NoDef ms "Enumerator#partition&")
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
    (Y : Blk) (st : St) (J : Nat → List Value → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i ts fs s (e : Env), J i ts fs s → J i ts fs { s with env := e })
    (hJh : ∀ i ts fs s (t : Heap), J i ts fs s → J i ts fs { s with heap := s.heap ++ t })
    (hJq : ∀ i ts fs s j (o : HeapObj), PartW h j → J i ts fs s → J i ts fs { s with heap := s.heap.set j o })
    (hJ0 : J 0 [] [] st)
    (hY : ∀ i (_ : i < (chunkAccK (ks.zip ys)).2.length) ts fs s v, J i ts fs s →
      HeapUpd (fun j => h.length ≤ j) h s.heap → h.length + 1 < s.heap.length →
      runRF (h.length + 2) (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then ts ++ [v] else ts) (if v'.truthy then fs else fs ++ [v]) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#partition") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error chunkReservedError, s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (ts fs : List Value) (e : Env) (F : List Env),
        J (chunkAccK (ks.zip ys)).2.length ts fs { s' with env := e, frames := F } := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have hmono : ∀ {H}, HeapUpd (PartW h) (h ++ [.arr [], .arr []]) H → HeapUpd (fun j => h.length ≤ j) h H :=
    fun hu => HeapUpd.mono (fun j (hj : PartW h j) => by rcases hj with hj | hj <;> omega) ((HeapUpd.append _ _ _).trans hu)
  have hpack := enumr_chunk_pack_errK (W := PartW h) (k := k) (c := c) hms0 hms1 hms2
    (by simp [PartW]; omega) (by simp [PartW]; omega) (by simp [PartW]; omega)
    (fieldsGet_append_list hf [HeapObj.arr [], HeapObj.arr []]) hrecv hmeth (arrGet_append_list hw _)
    (arrGet_append_list ha _) hj hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (hmono hu))
    (fun k' c' s hm hu => hkeyr k' c' s hm (hmono hu)) hck hr
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_assoc] at hpack
  exact enumr_partition_errW hms hpack Y st J hst hJe hJh hJq hJ0 hY

end SpinelSem
