import SpinelSem.EndlessTakeLemmas
import SpinelSem.ChunkKeyIndexLemmas

/-!
# 段階102: 終わりのない列の `each_with_index`

docs/decisions/2026-12-05-frange-last-endless-index.md。段階74 の Enumerator の `each_with_index` の一般の仕様
（`enumr_each_with_index_endW`）は、`%each_pack` が値を `n` 個渡して終わる形（`ChunkYields`）か、途中で例外で止まる形
（`ChunkErrW`）を前提にしていた。終わりのない列の `%each_pack` は自分では終わらないので、段階85 の `PackUntilW`（遅くとも
`N` 番目で `break` すれば止まる）を前提にした形を足す。

`each_with_index` の本体は `break` しない（ブロックの値を使わない）ので、止めるのは利用者のブロックの `break` だけになる。
利用者のブロックの `break w` は、ブロックを書いた呼び出しまで `brkOut d w` のまま伝わる（`d` はブロックを書いた側の `frames`
の長さ。`each_with_index` の中の `%each_pack` の呼び出しでは捕まえない）。

- `wi_core_untilW`: `each_with_index` と `with_index(o)` に共通する繰り返し（添字を `o + i` から数える。段階103 で切り出した。
  docs/decisions/2026-12-05-endless-with-index.md）
- `enumr_each_with_index_untilW`: **Enumerator の `each_with_index` の一般の仕様（自分では終わらない形）**
- `enumr_aseq_inf_each_with_index`: 終わりのない ArithmeticSequence の当てはめ
-/

namespace SpinelSem

/-- 捕まえる呼び出しの深さと違う `brkOut` は、`callBlockO` をそのまま通り抜ける。 -/
theorem callBlockO_brkOut_ne {inv : St → Outcome Value} {st s : St} {d : Nat} {v : Value}
    (h : inv { st with frames := st.env :: st.frames } = (.error (.brkOut d v), s)) (hd : d ≠ st.frames.length) :
    callBlockO inv st = (.error (.brkOut d v), s) := by
  simp [callBlockO, h, hd]

/-- `with_index`・`each_with_index`（`enumrWithIndexE`）が `%each_pack` に渡すブロックの本体。 -/
def wiBodyE : Expr :=
  .seq (.assign enumY (.yield [.var enumX, .var enumI]))
    (.seq (.assign enumI (.binop .add (.var enumI) (.int 1))) (.var enumY))

/-- **`with_index`・`each_with_index` の本体の繰り返し（自分では終わらない形）**: 添字 `%i` が `o` の環境 `E1` で、`%each_pack` に
`wiBodyE` のブロックをつけて呼ぶと、`i` 番目の値と添字 `o + i` を利用者のブロック `Y` に渡し、`Y` が `break` で抜けたところで止まる。
`enumr_each_with_index_untilW`（`o = 0`）と段階103 の `with_index(o)` の仕様が共有する。 -/
theorem wi_core_untilW {ms : Methods} {k a N : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop} {o : Int}
    (hfit : ∀ j : Nat, j ≤ N → Fits c.mode (o + j))
    (hpack : PackUntilW (fun _ => False) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h N R)
    (Y : Blk) (st : St) (E1 : Env) (hI : List.lookup "%i" E1 = some (.int o))
    (hm : List.lookup blockMarker E1 = some (.bool true)) (hx : List.lookup "%x" E1 = none)
    (hy : List.lookup "%y" E1 = none) (hc : List.lookup "%c" E1 = none)
    (J : Nat → St → Prop) (Q : Nat → Value → St → Prop) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i, i ≤ N → ∀ s v, J i s → s.frames.length = st.frames.length → (∃ t, s.heap = h ++ t) → R i s.heap v →
      (i < N ∧ ∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        Q d w s')) :
    ∃ d w s', callBlockO (table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
        { c with blk := some (yieldBlkO [enumX] [enumX, enumY, cmpVar]
          (denote (table ms (k + 4)) wiBodyE { c with blk := some Y })) })
        (St.mk E1 st.out st.heap st.frames) =
        (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (∃ t, s'.heap = h ++ t) ∧ Q d w s' := by
  generalize hYB : yieldBlkO _ _ _ = YB
  let J' : Nat → St → Prop := fun i s => ∃ E F, s.frames = E :: F ∧ F.length = st.frames.length ∧
    List.lookup "%i" E = some (.int (o + i)) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧ J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧ (∃ t, s.heap = h ++ t) ∧ Q d w s
  obtain ⟨t0, ht0⟩ := hst
  have hJ'0 : J' 0 (St.mk E1 st.out st.heap (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, rfl, rfl, by simpa using hI, hm, hx, hy, hc, ?_⟩
    have := hJe _ _ E1 hJ0
    simpa using this
  obtain ⟨e, s', hrun, d, w, rfl, hd, ht1, hQ⟩ := hpack YB
    (St.mk E1 st.out st.heap (E1 :: st.frames)) J' Q' (heapUpd_false_iff.2 ⟨t0, ht0⟩)
    (fun i s e ⟨E, F, hF, hFl, h1, h2, h3, h4, h5, hJ⟩ => ⟨E, F, hF, hFl, h1, h2, h3, h4, h5, hJe _ _ e hJ⟩)
    (fun i s t ⟨E, F, hF, hFl, h1, h2, h3, h4, h5, hJ⟩ => ⟨E, F, hF, hFl, h1, h2, h3, h4, h5, hJh _ _ t hJ⟩)
    hJ'0 (by
      intro i hi s v ⟨E, F, hF, hFl, hI, hm, hx, hy, hc, hJs⟩ hus hR
      subst hYB
      have hJ1 : J i { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hI1 : (E.set "%x" v).lookup "%i" = .int (o + i) := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hI)]
      rcases hY i hi _ v hJ1 hFl (heapUpd_false_iff.1 hus) hR with
        ⟨hiN, v', s2, hY2, he2, hf2, ⟨t, ht⟩, hJ2⟩ | ⟨d, w, s2, hY2, hd, ⟨t, ht⟩, hQ2⟩
      · left
        have hfi : Fits c.mode (o + i + 1) := by
          have := hfit (i + 1) (by omega); simpa [Int.add_assoc] using this
        simp at he2 hf2
        refine ⟨hiN, v', St.mk s.env s2.out s2.heap
          (restoreVars E [enumX, enumY, cmpVar] (((E.set "%x" v).set "%y" v').set "%i" (.int (o + i + 1))) :: s2.frames),
          ?_, rfl, heapUpd_false_iff.2 ⟨t, ht⟩, ?_⟩
        · rw [yieldBlkO_cons hF]
          simp [wiBodyE, bindParams, yieldArgs_one, enumX, enumY, enumI, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
            hI1, yieldM, yieldO, hm1, hY2, he2, Env.lookup_set_self, assign_run, binop, binopO, evalBinOp_add hfi, liftE]
        · refine ⟨restoreVars E [enumX, enumY, cmpVar] (((E.set "%x" v).set "%y" v').set "%i" (.int (o + i + 1))), s2.frames,
            rfl, by rw [hf2, hFl], ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_self, Int.add_assoc]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ s.env hJ2
            simpa using this
      · right
        obtain ⟨t', ht'⟩ := heapUpd_false_iff.1 hus
        refine ⟨d, w, s2, ?_, by simp; omega, d, w, rfl, hd, ⟨t' ++ t, by simp at ht; rw [ht, ht']; simp⟩, hQ2⟩
        rw [yieldBlkO_cons hF]
        simp [wiBodyE, bindParams, yieldArgs_one, enumX, enumY, enumI, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
          hI1, yieldM, yieldO, hm1, hY2])
  have hcb := callBlockO_brkOut_ne (st := St.mk E1 st.out st.heap st.frames) hrun (by simp; omega)
  exact ⟨d, w, s', hcb, hd, ht1, hQ⟩


/-- **Enumerator の `each_with_index` の一般の仕様（自分では終わらない形）**: 番地 `a` の Enumerator の `%each_pack` が、遅くとも
`N` 番目で `break` すれば止まる形（`PackUntilW`）で値を順に渡す（`R i`）とき、`each_with_index { |v, i| ... }` は `i` 番目の
値と添字 `i` をブロックに渡す。ブロックは、`N` より前では成功して不変条件 `J i` を `J (i + 1)` に進めるか、`break w`
（`brkOut d w`、`d` は `each_with_index` を呼ぶ前の `frames` の長さより小さい）で抜け、遅くとも `N` 番目で抜ける。
そのとき `each_with_index` はその `brkOut d w` を、ブロックが抜けたときの状態のまま返す（ブロックを書いた呼び出しの
`callBlockO` が値 `w` にする）。ブロックはヒープの末尾に足すだけで、`frames` の長さを変えない。Spinel のモードでは `N` が
`2^63 - 1` より小さいこと（添字を1ずつ足すため）。 -/
theorem enumr_each_with_index_untilW {ms : Methods} {k a N : Nat} {fs : List (String × Value)} {sm : String} {c : Ctx}
    {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#each_with_index&")
    (hf : fieldsGet h a = some fs) (hmeth : Env.lookup fs enumrMeth = .sym sm)
    (hcs : patsMatch c.mode (.sym sm) (enumrValueKinds.map CasePat.sym) = .ok false)
    (hmode : c.mode = .cruby ∨ N < 9223372036854775807)
    (hpack : PackUntilW (fun _ => False) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h N R)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Nat → Value → St → Prop) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i, i ≤ N → ∀ s v, J i s → s.frames.length = st.frames.length → (∃ t, s.heap = h ++ t) → R i s.heap v →
      (i < N ∧ ∃ v' s', Y [v, .int i] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int i] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        Q d w s')) :
    ∃ d w s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (∃ t, s'.heap = h ++ t) ∧ Q d w s' := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hfits := fits_of_n hmode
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
  simp [denote, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  simp only [hcs]
  simp [pickM, denoteList, enumrWithIndexE, denote, rubym, liftE, Env.set, enumI, blockGivenM, blockMarker, List.lookup,
    selfVal, evalSelf, denoteArgs_nil, bindO, catchRetO, selfKey]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  have hYB' : yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 4)) wiBodyE { c with blk := some Y }) = YB := by
    rw [← hYB]; congr 1; simp [wiBodyE, denote, rubym, enumI]
  subst hYB'
  obtain ⟨d, w, s', hrun, hd, ht, hQ⟩ := wi_core_untilW (o := 0) (fun j hj => by simpa using hfits j hj) hpack Y st
    [("%i", Value.int 0), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)] rfl rfl rfl rfl rfl J Q
    ⟨t0, ht0⟩ hJe hJh hJ0 (fun i hi s v hJ hfl hh hR => by simpa using hY i hi s v hJ hfl hh hR)
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hrun]
  exact ⟨d, w, s', rfl, hd, ht, hQ⟩

/-- **終わりのない ArithmeticSequence の `each_with_index`**: 番地 `a` の Enumerator が内部の配列 `[a', a', nil, s, false]`
（番地 `w`）の `%aseq_y` を覚えていれば、`each_with_index { |v, i| ... }` はブロックに `a' + i * s` と添字 `i` を順に渡す。
ブロックは `N` より前では成功して不変条件を進めるか `break` で抜け、遅くとも `N` 番目で抜けること。値が Fixnum の範囲に
収まり、`N` が燃料より小さいこと。 -/
theorem enumr_aseq_inf_each_with_index {ms : Methods} {k a w N : Nat} {fs : List (String × Value)} {a' s : Int} {c : Ctx}
    {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Array#%aseq_y&") (hms2 : NoDef ms "Enumerator#each_with_index&")
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet st.heap w = some [.int a', .int a', .nil, .int s, .bool false]) (hs : s ≠ 0)
    (hfa : fixnumOk a' = true) (hfs : fixnumOk s = true) (hfix : ∀ i ≤ N, fixnumOk (a' + i * s) = true)
    (hfuel : N < c.fuel) (hmode : c.mode = .cruby ∨ N < 9223372036854775807)
    (Y : Blk) (J : Nat → St → Prop) (Q : Nat → Value → St → Prop)
    (hJe : ∀ i x (e : Env), J i x → J i { x with env := e })
    (hJh : ∀ i x (t : Heap), J i x → J i { x with heap := x.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i, i ≤ N → ∀ x, J i x → x.frames.length = st.frames.length → (∃ t, x.heap = st.heap ++ t) →
      (i < N ∧ ∃ v' x', Y [.int (a' + i * s), .int i] x = (.ok v', x') ∧ x'.env = x.env ∧
        x'.frames.length = x.frames.length ∧ (∃ t, x'.heap = x.heap ++ t) ∧ J (i + 1) x') ∨
      (∃ d v x', Y [.int (a' + i * s), .int i] x = (.error (.brkOut d v), x') ∧ d < st.frames.length ∧
        (∃ t, x'.heap = x.heap ++ t) ∧ Q d v x')) :
    ∃ d v x', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.brkOut d v), x') ∧ d < st.frames.length ∧ (∃ t, x'.heap = st.heap ++ t) ∧ Q d v x' :=
  enumr_each_with_index_untilW hms2 hf hmeth (by cases c.mode <;> rfl) hmode
    (enumr_aseq_inf_untilW (k := k) (hms "Enumerator#%each_pack&" (by decide)) hms1 (fun h => h) (fun h => h) hf hrecv hmeth
      hw hs hfa hfs hfix hfuel)
    Y st J Q ⟨[], by simp⟩ hJe hJh hJ0
    (fun i hi x v hJ hfl hh hR => by simp only [infR] at hR; subst hR; exact hY i hi x hJ hfl hh)

end SpinelSem
