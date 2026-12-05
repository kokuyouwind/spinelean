import SpinelSem.EndlessWithIndexLemmas
import SpinelSem.ChunkKeyIndexLemmas

/-!
# 段階105: ブロックの値を使う `with_index`・`each_with_index`（`map.with_index(1).each { ... }`）

docs/decisions/2026-12-06-enumerator-block-value.md。`[3, 4].map.with_index(1).each { |x, i| x * i }` は、Enumerator の `each` が
`with_index(1)` の本体を通って `map` にブロックを渡すので、ブロックの値を集めた新しい配列 `[3, 8]` を返す（CRuby。Spinel は元の配列を
返す。`reports/2026-12-05-with-index-enumerator-each-value.md`）。段階104 までは、覚えたメソッドがブロックの値を使うもの（`map` など）
なら意味論の対象外だった。

- `PackMaps`: **値を順に渡し、ブロックの値を集めた新しい配列を返す呼び出し**（`map` の Enumerator の `%each_pack`）の約束ごと
- `blockLoop_arr_vals`: 組み込みの繰り返しで、各回のブロックの値が決まっているときの値の列
- `arr_map_packMaps`: 配列の `map` の Enumerator の `%each_pack` が `PackMaps` を満たす
- `wi_core_maps`: `with_index`・`each_with_index` の本体の繰り返し（`PackMaps` の形。`wi_core_untilW` の値を集める形）
- `enumr_with_index_maps`・`enumr_each_with_index_maps`・`enumr_wi_each_maps`: ブロックつきの `with_index(o)`・`each_with_index` と、
  ブロックなしの `with_index(o)` の Enumerator の `each` の一般の仕様
- `arr_map_enumr`: ブロックなしの `xs.map` は配列の `map` を覚えた Enumerator を作る
-/

namespace SpinelSem

/-! ## 値を集める呼び出しの約束ごと -/

/-- **値を順にブロックに渡し、ブロックの値を集めた新しい配列を返す呼び出し**: ブロック `y` が `i` 番目（`i < n`）の値 `v`
（`R i` を満たす）を受けて値 `G i` を返し、不変条件 `J i` を `J (i + 1)` に進めてヒープを末尾に伸ばすだけなら、`run y st` は
ヒープの末尾に配列 `[G 0, ..., G (n - 1)]` を置いてその番地を返す。 -/
def PackMaps (run : Blk → St → Outcome Value) (h : Heap) (n : Nat) (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (G : Nat → Value), (∃ t, st.heap = h ++ t) →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → (∃ t, s.heap = h ++ t) → R i s.heap v →
      ∃ s', y [v] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') →
    ∃ s', run y st = (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr ((List.range n).map G)] }) ∧
      s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J n s'

/-- 配列 `ys`（番地 `b`）の繰り返しで、`i` 回目のブロックの値が `G i` に決まっているなら、集めた値の列は `G i, G (i + 1), ...`。 -/
theorem blockLoop_arr_vals {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value} {G : Nat → Value}
    (I : Nat → St → Prop) (hh : ∀ i s, I i s → arrGet s.heap b = some ys)
    (hstep : ∀ i (hi : i < ys.length) s, I i s → ∃ s', blk [ys[i]] s = (.ok (G i), s') ∧ I (i + 1) s') :
    ∀ n i s, ys.length - i < n → i ≤ ys.length → I i s →
      ∃ s', blockLoop blk (arrNext b) i n s = (.ok ((List.range' i (ys.length - i)).map G), s') ∧ I ys.length s' := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    have hb := hh i s hI
    by_cases hlt : i < ys.length
    · obtain ⟨s1, h1, hI1⟩ := hstep i hlt s hI
      obtain ⟨s2, h2, hI2⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
      refine ⟨s2, ?_, hI2⟩
      have hr : List.range' i (ys.length - i) = i :: List.range' (i + 1) (ys.length - (i + 1)) := by
        rw [show ys.length - i = (ys.length - (i + 1)) + 1 by omega]; rfl
      rw [hr]
      simp [blockLoop, arrNext, hb, List.getElem?_eq_getElem hlt, h1, h2]
    · have hi' : i = ys.length := by omega
      subst hi'
      refine ⟨s, ?_, hI⟩
      simp [blockLoop, arrNext, hb]

/-- **配列の `map` の Enumerator の `%each_pack`**: 番地 `a` の Enumerator が配列 `ys`（番地 `b`）の `map` を覚えていれば、
`%each_pack` は配列の要素を順にブロックに渡し、ブロックの値を集めた新しい配列を返す（`[1, 2].map.each { ... }` の `map`）。 -/
theorem arr_map_packMaps {ms : Methods} {k a b : Nat} {fs : List (String × Value)} {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "map") (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel) :
    PackMaps (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      h ys.length (seqR ys) := by
  intro y st J G hh hJ hJh h0 hy
  obtain ⟨t0, ht0⟩ := hh
  have hf' : fieldsGet st.heap a = some fs := by rw [ht0]; exact fieldsGet_append_list hf _
  have ha' : arrGet st.heap b = some ys := by rw [ht0]; exact arrGet_append_list ha _
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%each_pack&" (by decide)
  simp only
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
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, enumrKinds, enumrCallE, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  simp only [denoteList, pickM]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv, denoteArgs_nil, List.lookup]
  rw [sendBlock_array]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let c' : Ctx := { mode := c.mode, fuel := c.fuel, blk := some y }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM [enumX] [enumX, enumY] (do let l ← denoteArgs (table ms (k + 1)) [Expr.var enumX]; yieldM l)).run ws c' s
  let I : Nat → St → Prop := fun i s => J i s ∧ (∃ t, s.heap = h ++ t) ∧ s.env = P0
  have hstep : ∀ i (hi : i < ys.length) s, I i s → ∃ s', blk [ys[i]] s = (.ok (G i), s') ∧ I (i + 1) s' := by
    intro i hi s ⟨hJs, hhs, hes⟩
    have hJ1 := hJ i s (P0.set enumX ys[i]) hJs
    have hmk : List.lookup blockMarker (P0.set enumX ys[i]) = some (.bool true) := by
      simp [P0, Env.set, List.lookup, blockMarker, enumX]
    obtain ⟨s', h1, he1, ⟨t2, hh1⟩, hJ2⟩ := hy i hi _ ys[i] hJ1 hhs ⟨hi, rfl⟩
    obtain ⟨t1, ht1⟩ := hhs
    refine ⟨{ s' with env := P0 }, ?_, hJ _ _ _ hJ2, ⟨t1 ++ t2, by simp [hh1, ht1]⟩, rfl⟩
    simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
      yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
    rw [he1]; simp [P0, restoreVars, Env.set, List.lookup, enumX, enumY]
  obtain ⟨s', hl, hJ', hh', -⟩ := blockLoop_arr_vals (G := G) I
    (fun i s hs => by obtain ⟨t, ht⟩ := hs.2.1; rw [ht]; exact arrGet_append_list ha t) hstep c.fuel 0
    { env := P0, out := st.out, heap := st.heap, frames := st.frames } (by omega) (by omega)
    (show I 0 _ from ⟨hJ 0 st P0 h0, ⟨t0, ht0⟩, rfl⟩)
  simp only [Nat.sub_zero, ← List.range_eq_range'] at hl
  refine ⟨{ s' with env := st.env }, ?_, rfl, hh', hJ _ _ _ hJ'⟩
  show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
    | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
  simp only [blockSendO, catchBrkO, allocO]
  erw [hl]
  rfl

/-! ## `with_index`・`each_with_index` の本体（値を集める形） -/

/-- **`with_index`・`each_with_index` の本体の繰り返し（値を集める形）**: 添字 `%i` が `o` の環境 `E1` で、`%each_pack` が値を
集める形（`PackMaps`）なら、`wiBodyE` のブロックは `i` 番目の値と添字 `o + i` を利用者のブロック `Y` に渡し、その値 `G i` を
`%each_pack` に返す。結果は `G` を並べた新しい配列。`wi_core_untilW` の、正常に終わって値を集める形。 -/
theorem wi_core_maps {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop} {o : Int}
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j))
    (hpack : PackMaps (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h n R)
    (Y : Blk) (st : St) (E1 : Env) (hI : List.lookup "%i" E1 = some (.int o))
    (hm : List.lookup blockMarker E1 = some (.bool true)) (hx : List.lookup "%x" E1 = none)
    (hy : List.lookup "%y" E1 = none) (hc : List.lookup "%c" E1 = none)
    (J : Nat → St → Prop) (G : Nat → Value) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → (∃ t, s.heap = h ++ t) → R i s.heap v →
      ∃ s', Y [v, .int (o + i)] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', callBlockO (table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
        { c with blk := some (yieldBlkO [enumX] [enumX, enumY, cmpVar]
          (denote (table ms (k + 4)) wiBodyE { c with blk := some Y })) })
        (St.mk E1 st.out st.heap st.frames) =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr ((List.range n).map G)] }) ∧
        (∃ t, s'.heap = h ++ t) ∧ J n s' := by
  generalize hYB : yieldBlkO _ _ _ = YB
  let J' : Nat → St → Prop := fun i s => ∃ E F, s.frames = E :: F ∧
    List.lookup "%i" E = some (.int (o + i)) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧ J i { s with frames := F }
  obtain ⟨t0, ht0⟩ := hst
  have hJ'0 : J' 0 (St.mk E1 st.out st.heap (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, rfl, by simpa using hI, hm, hx, hy, hc, ?_⟩
    have := hJe _ _ E1 hJ0
    simpa using this
  obtain ⟨s', hrun, -, ht1, E, F, hF, hIn, hmn, hxn, hyn, hcn, hJn⟩ := hpack YB
    (St.mk E1 st.out st.heap (E1 :: st.frames)) J' G ⟨t0, ht0⟩
    (fun i s e ⟨E, F, hF, h1, h2, h3, h4, h5, hJ⟩ => ⟨E, F, hF, h1, h2, h3, h4, h5, hJe _ _ e hJ⟩)
    (fun i s t ⟨E, F, hF, h1, h2, h3, h4, h5, hJ⟩ => ⟨E, F, hF, h1, h2, h3, h4, h5, hJh _ _ t hJ⟩)
    hJ'0 (by
      intro i hi s v ⟨E, F, hF, hI, hm, hx, hy, hc, hJs⟩ hus hR
      subst hYB
      have hJ1 : J i { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hI1 : (E.set "%x" v).lookup "%i" = .int (o + i) := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hI)]
      obtain ⟨s2, hY2, he2, ⟨t, ht⟩, hJ2⟩ := hY i hi _ v hJ1 hus hR
      have hfi : Fits c.mode (o + i + 1) := by
        have := hfit (i + 1) (by omega); simpa [Int.add_assoc] using this
      simp at he2
      refine ⟨St.mk s.env s2.out s2.heap
        (restoreVars E [enumX, enumY, cmpVar] (((E.set "%x" v).set "%y" (G i)).set "%i" (.int (o + i + 1))) :: s2.frames),
        ?_, rfl, ⟨t, ht⟩, ?_⟩
      · rw [yieldBlkO_cons hF]
        simp [wiBodyE, bindParams, yieldArgs_one, enumX, enumY, enumI, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
          hI1, yieldM, yieldO, hm1, hY2, he2, Env.lookup_set_self, assign_run, binop, binopO, evalBinOp_add hfi, liftE]
      · refine ⟨restoreVars E [enumX, enumY, cmpVar] (((E.set "%x" v).set "%y" (G i)).set "%i" (.int (o + i + 1))), s2.frames,
          rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
        · simp [lookup_set_self, Int.add_assoc]
        · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
        · simp
        · simp
        · simp
        · have := hJe _ _ s.env hJ2
          simpa using this)
  have hcb := callBlockO_ok (st := St.mk E1 st.out st.heap st.frames) hrun hF
  refine ⟨{ s' with env := E, frames := F }, hcb, ht1, ?_⟩
  have := hJe _ _ E hJn
  simpa using this

/-! ## Enumerator のメソッド -/

/-- **ブロックつきの Enumerator の `with_index(o)`（値を集める形）**: 番地 `a` の Enumerator の `%each_pack` が値を集める形
（`PackMaps`）なら、`with_index(o) { |v, i| ... }` は `i` 番目の値と添字 `o + i` をブロックに渡し、ブロックの値 `G i` を並べた
新しい配列を返す（`xs.map.with_index(1) { |x, i| x * i }`）。添字 `o + j`（`j ≤ n`）が整数のモードに収まること。 -/
theorem enumr_with_index_maps {ms : Methods} {k a n : Nat} {c : Ctx}
    {h : Heap} {R : Nat → Heap → Value → Prop} {o : Int}
    (hms : NoDef ms "Enumerator#with_index&")
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j))
    (hpack : PackMaps (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h n R)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (G : Nat → Value) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → (∃ t, s.heap = h ++ t) → R i s.heap v →
      ∃ s', Y [v, .int (o + i)] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" a, .int o] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr ((List.range n).map G)] }) ∧
        s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J n s' := by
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
  obtain ⟨s', hrun, ht, hJn⟩ := wi_core_maps hfit hpack Y st
    [("%i", Value.int o), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a), ("%a", Value.int o)]
    rfl rfl rfl rfl rfl J G hst hJe hJh hJ0 hY
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hrun]
  exact ⟨{ s' with env := st.env }, rfl, rfl, ht, hJe _ _ _ hJn⟩

/-- **ブロックつきの Enumerator の `each_with_index`（値を集める形）**: `enumr_with_index_maps` の添字を 0 から数える形
（`xs.map.each_with_index { |x, i| x + i }`）。Spinel のモードでは `n` が `2^63 - 1` より小さいこと。 -/
theorem enumr_each_with_index_maps {ms : Methods} {k a n : Nat} {c : Ctx}
    {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#each_with_index&")
    (hmode : c.mode = .cruby ∨ n < 9223372036854775807)
    (hpack : PackMaps (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h n R)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (G : Nat → Value) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → (∃ t, s.heap = h ++ t) → R i s.heap v →
      ∃ s', Y [v, .int i] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr ((List.range n).map G)] }) ∧
        s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J n s' := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hfits := fits_of_n hmode
  have hpr : (enumrWithIndexE (.int 0)).hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEachWithIndex]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  simp only [hpr, withHomeO_false]
  simp [enumrWithIndexE, denote, rubym, liftE, Env.set, enumI, blockGivenM, blockMarker, List.lookup,
    selfVal, evalSelf, denoteArgs_nil, bindO, catchRetO, selfKey, isAM]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  have hYB' : yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 4)) wiBodyE { c with blk := some Y }) = YB := by
    rw [← hYB]; congr 1; simp [wiBodyE, denote, rubym, enumI]
  subst hYB'
  obtain ⟨s', hrun, ht, hJn⟩ := wi_core_maps (o := 0) (fun j hj => by simpa using hfits j hj) hpack Y st
    [("%i", Value.int 0), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)] rfl rfl rfl rfl rfl J G
    hst hJe hJh hJ0 (fun i hi s v hJ hh hR => by simpa using hY i hi s v hJ hh hR)
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hrun]
  exact ⟨{ s' with env := st.env }, rfl, rfl, ht, hJe _ _ _ hJn⟩

/-- **ブロックなしの `with_index(o)` の Enumerator の `each`（値を集める形）**: 番地 `a` の Enumerator が、番地 `b` の Enumerator の
`with_index(o)` を覚えていて、`b` の `%each_pack` が値を集める形（`PackMaps`）なら、`each { |v, i| ... }` は `b` の
`with_index(o) { |v, i| ... }` と同じく、ブロックの値を並べた新しい配列を返す（`xs.map.with_index(1).each { |x, i| x * i }`）。 -/
theorem enumr_wi_each_maps {ms : Methods} {k a b n : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {R : Nat → Heap → Value → Prop} {o : Int}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Enumerator#%with_index_each&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "with_index") (harg : Env.lookup fs enumrArg = .int o)
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j))
    (hpack : PackMaps (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" b] { c with blk := some y } s) h n R)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (G : Nat → Value) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → (∃ t, s.heap = h ++ t) → R i s.heap v →
      ∃ s', Y [v, .int (o + i)] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr ((List.range n).map G)] }) ∧
        s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J n s' := by
  obtain ⟨t0, ht0⟩ := hst
  have hf' : fieldsGet st.heap a = some fs := by rw [ht0]; exact fieldsGet_append_list hf _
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
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  have hcs17 : caseSelect c.mode (Value.sym "with_index") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 17 := by
    cases c.mode <;> rfl
  simp only [hcs17, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE false)) _ 17 (by decide)]
  simp [enumrKinds, enumrCallE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv, harg, denoteArgs_cons,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hFW : yieldBlkO _ _ _ = FW
  have hFW' : yieldBlkO [enumX, enumY] [enumX, enumY]
      (denote (table ms (k + 5)) (.yield [.var enumX, .var enumY]) { c with blk := some Y }) = FW := by
    rw [← hFW]; congr 1
  clear hFW
  -- `%with_index_each`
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
  subst hYB'
  let E0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let st0 : St := ⟨E0, st.out, st.heap, E0 :: st.frames⟩
  let J0 : Nat → St → Prop := fun i s => ∃ E F, s.frames = E :: F ∧
    List.lookup blockMarker E = some (.bool true) ∧ List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧
    J i { s with frames := F }
  have hJ00 : J0 0 st0 := by
    refine ⟨E0, st.frames, rfl, rfl, rfl, rfl, ?_⟩
    have := hJe _ _ E0 hJ0
    simpa using this
  obtain ⟨s', hrun, ht, E, F, hF, -, -, -, hJn⟩ := wi_core_maps hfit hpack FW st0
    [("%i", .int o), ("%block", .bool true), ("self", .ref "Enumerator" b), ("%a", .int o)] rfl rfl rfl rfl rfl J0 G
    ⟨t0, ht0⟩
    (fun i s e ⟨E, F, hF, h1, h2, h3, hJ⟩ => ⟨E, F, hF, h1, h2, h3, hJe _ _ e hJ⟩)
    (fun i s t ⟨E, F, hF, h1, h2, h3, hJ⟩ => ⟨E, F, hF, h1, h2, h3, hJh _ _ t hJ⟩)
    hJ00 (by
      intro i hi s v ⟨E, F, hF, hm, hx, hy, hJs⟩ hus hR
      have hJ1 : J i { env := (E.set "%x" v).set "%y" (.int (o + i)), out := s.out, heap := s.heap, frames := F } :=
        hJe _ _ _ hJs
      obtain ⟨s2, hY2, he2, ⟨t, ht⟩, hJ2⟩ := hY i hi _ v hJ1 hus hR
      refine ⟨{ s2 with env := s.env, frames := E :: s2.frames }, ?_, rfl, ⟨t, ht⟩, ?_⟩
      · subst hFW'; exact fwdBlk2_ok hm hx hy hF hY2 he2
      · refine ⟨E, s2.frames, rfl, hm, hx, hy, ?_⟩
        have := hJe _ _ s.env hJ2
        simpa using this)
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hrun]
  simp only [popFrameO, hF]
  refine ⟨{ s' with env := st.env, frames := F }, rfl, rfl, ht, ?_⟩
  have := hJe _ _ st.env hJn
  simpa using this

/-! ## ブロックなしの `xs.map` -/

/-- 組み込みの `Array#map` の本体（ブロックなしなら `map` を覚えた Enumerator を作る）。 -/
def arrMapBodyE : Expr :=
  .ite .blockGiven
    (.seq (.assign "%r" (.arr []))
      (.seq (.sendBlock .self "each" [] ["%x"] ["%x", "%y", "%c"] (.send (.var "%r") "<<" [.yield [.var "%x"]]))
        (.var "%r")))
    (.new "Enumerator" [.self, .sym "map", .nil])

theorem builtinEnumTarget_arrMap :
    builtinEnumTarget? "Array#map" = some ({ name := "Array#map", params := ["self"], body := arrMapBodyE }, false) := by
  with_unfolding_all rfl

/-- `xs.map`（ブロックなし）は、ヒープの末尾に、配列の `map` を覚えた Enumerator を作る（位置 0）。 -/
theorem arr_map_enumr {ms : Methods} {k b : Nat} {c : Ctx} {st : St} (hms : EnumrFree ms) (hr : NoDef ms "Array#map") :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) "map" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      EnumSt (st.heap ++ [.fields fs]) st.heap.length (.ref "Array" b) (.sym "map") .nil 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  simp [dispatch, dispatchO]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_arrMap, invokeBuiltinO, invokeDefO]
  have hpr : arrMapBodyE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [arrMapBodyE, denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons,
    denoteArgs_nil, newObj, ctorName, methodKey, symLit]
  simp only [table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨_, fieldsGet_append_self _ _, ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, Value.truthy]

/-! ## 配列の `map` の Enumerator の当てはめ -/

/-- 配列の要素 `ys` についてのブロックの前提を、`seqR ys` の形にする。 -/
theorem seqR_step {ys : List Value} {Y : Blk} {J : Nat → St → Prop} {G : Nat → Value} {h : Heap} {f : Nat → Value}
    (hY : ∀ i (hi : i < ys.length) s, J i s → (∃ t, s.heap = h ++ t) →
      ∃ s', Y [ys[i], f i] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∀ i (_ : i < ys.length) s v, J i s → (∃ t, s.heap = h ++ t) → seqR ys i s.heap v →
      ∃ s', Y [v, f i] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s' := by
  intro i hi s v hJ hh ⟨hi', hv⟩
  subst hv
  exact hY i hi' s hJ hh

/-- **`xs.map.with_index(o).each { |x, i| ... }`**: 番地 `a` の Enumerator が、配列 `ys`（番地 `r`）の `map` を覚えた番地 `b` の
Enumerator の `with_index(o)` を覚えていれば、`each` はブロックに `ys[i]` と添字 `o + i` を順に渡し、ブロックの値 `G i` を並べた
新しい配列を返す。ブロックは不変条件 `J i` を `J (i + 1)` に進め、ヒープを末尾に伸ばすだけ。 -/
theorem arr_map_wi_each {ms : Methods} {k a b r : Nat} {fs fsb : List (String × Value)} {ys : List Value} {c : Ctx}
    {h : Heap} {o : Int}
    (hms : EnumrFree ms) (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Enumerator#%with_index_each&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "with_index") (harg : Env.lookup fs enumrArg = .int o)
    (hfb : fieldsGet h b = some fsb) (hrecvb : Env.lookup fsb enumrRecv = .ref "Array" r)
    (hmethb : Env.lookup fsb enumrMeth = .sym "map") (hr : arrGet h r = some ys) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (G : Nat → Value) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (hi : i < ys.length) s, J i s → (∃ t, s.heap = h ++ t) →
      ∃ s', Y [ys[i], .int (o + i)] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr ((List.range ys.length).map G)] }) ∧
        s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J ys.length s' :=
  enumr_wi_each_maps hms0 hms1 hf hrecv hmeth harg hfit
    (arr_map_packMaps (k := k + 2) hms hfb hrecvb hmethb hr hfuel) Y st J G hst hJe hJh hJ0
    (seqR_step (f := fun i => .int (o + i)) hY)

/-- **`xs.map.with_index(o) { |x, i| ... }`**（ブロックつきの `with_index`）: `arr_map_wi_each` と同じ値を返す。 -/
theorem arr_map_with_index {ms : Methods} {k b r : Nat} {fsb : List (String × Value)} {ys : List Value} {c : Ctx}
    {h : Heap} {o : Int}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#with_index&")
    (hfb : fieldsGet h b = some fsb) (hrecvb : Env.lookup fsb enumrRecv = .ref "Array" r)
    (hmethb : Env.lookup fsb enumrMeth = .sym "map") (hr : arrGet h r = some ys) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (G : Nat → Value) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (hi : i < ys.length) s, J i s → (∃ t, s.heap = h ++ t) →
      ∃ s', Y [ys[i], .int (o + i)] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" b, .int o] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr ((List.range ys.length).map G)] }) ∧
        s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J ys.length s' :=
  enumr_with_index_maps hms1 hfit (arr_map_packMaps (k := k + 2) hms hfb hrecvb hmethb hr hfuel) Y st J G hst hJe hJh hJ0
    (seqR_step (f := fun i => .int (o + i)) hY)

/-- **`xs.map.each_with_index { |x, i| ... }`**: ブロックに `ys[i]` と添字 `i` を渡し、ブロックの値を並べた新しい配列を返す。 -/
theorem arr_map_each_with_index {ms : Methods} {k b r : Nat} {fsb : List (String × Value)} {ys : List Value} {c : Ctx}
    {h : Heap}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_with_index&")
    (hfb : fieldsGet h b = some fsb) (hrecvb : Env.lookup fsb enumrRecv = .ref "Array" r)
    (hmethb : Env.lookup fsb enumrMeth = .sym "map") (hr : arrGet h r = some ys) (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (G : Nat → Value) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (hi : i < ys.length) s, J i s → (∃ t, s.heap = h ++ t) →
      ∃ s', Y [ys[i], .int i] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" b] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr ((List.range ys.length).map G)] }) ∧
        s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J ys.length s' :=
  enumr_each_with_index_maps hms1 hmode (arr_map_packMaps (k := k + 2) hms hfb hrecvb hmethb hr hfuel) Y st J G hst hJe hJh hJ0
    (seqR_step (f := fun i => .int i) hY)

end SpinelSem
