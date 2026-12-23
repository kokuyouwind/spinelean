import SpinelSem.ChunkTakeWhileLemmas

/-!
# `take_while` のブロックが、予約された Symbol のキーの例外より前に truthy でない値を返して止まる形

docs/decisions/2026-12-03-shift-uniq-block.md。

`ChunkErrW` は、`%each_pack` が `n` 個の値を渡したあと例外で止まる形で、ブロックはどれも値を返す（`break` しない）
ことを前提にしていた。ブロックが途中で `break` で抜けてもよい形 `ChunkErrStopsW`（`YieldProtocol.lean`）を前提にすると、`take_while` の
ブロックが例外より前に truthy でない値を返したときは、例外にならずにそこまでの区切りの配列を返すことが言える。予約された Symbol の
キーで止まる `chunk` の Enumerator の `%each_pack` が `ChunkErrStopsW` を満たすこと（`enumr_chunk_pack_errStopsKF`）は
`ChunkEachLemmas.lean` にある。

- `enumr_take_while_errStopsW`: Enumerator の `take_while` の一般の仕様（例外で止まるか、truthy でない値で止まって配列を返すか）
- `enumr_chunk_take_while_errStopsK`: 予約された Symbol のキーで止まる `chunk` の Enumerator の `take_while`
-/

namespace SpinelSem


/-! ## Enumerator の `take_while` -/

/-- **Enumerator の `take_while` の一般の仕様（例外で止まりうる形）**: `enumr_take_while_stopsW` と `enumr_take_while_errW` を合わせた形。
`%each_pack` が `n` 個の値を渡したあと例外で止まり、途中でブロックの `break` を素通りさせるなら（`ChunkErrStopsW`）、`take_while` は、
ブロックの値がどれも truthy なら `n` 個を集めたあと同じ例外で止まり（`J n vs`）、truthy でない値が来たらそこで止めて、それまでに
集めた値の配列を返す（`S vs`）。 -/
theorem enumr_take_while_errStopsW {ms : Methods} {k a n : Nat} {cl m : String} {rv : Value} {c : Ctx} {h : Heap}
    {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#take_while&") (hvo : ValsOther h a)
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
      s'.env = st.env ∧ arrGet s'.heap h.length = some vs ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ S vs s') :=
  (enumr_take_while_endW hms hvo rfl Y st J S hst hJe hJh hJq hSe hJ0 hY).2.1 cl m rv hpack

/-! ## 途中の要素で止まる（予約された Symbol のキーかブロックの例外。`ChunkStop`）`chunk` の Enumerator の `take_while` -/

/-- **`chunk` の Enumerator の `take_while`（途中の要素で止まりうる形）
**: `xs` の先頭の `ks.length` 個のキーが `ChunkKey` で次の要素で止まる（`ChunkStop`: キーが予約された Symbol か、ブロック（Proc）
が例外 `.exc cl msg rv` を起こす）とき、それまでに閉じた区切りを `rs` とする。ブロックの値の真偽が区切りごとに `sel` で決まるなら、
`take_while` は、`rs.all sel` なら区切りを全部集めたあと同じ例外で止まり、
そうでなければ例外にならずに `rs.takeWhile sel` を表す新しい配列を返す。 -/
theorem enumr_chunk_take_while_errStopsG {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {cl msg : String} {rv : Value} {sel : Value × List Value → Bool}
    (hms : NoDef ms "Enumerator#take_while&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hstop : ChunkStop (fun j => h.length ≤ j) ms c.mode h p ys[ks.length] (.exc cl msg rv)) (hck : ∀ v ∈ ks, ChunkKey v)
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
          (.error (.exc cl msg rv), s') ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
        ∃ (vs : List Value) (e : Env) (F : List Env), arrGet s'.heap h.length = some vs ∧
          RunsAtF (h.length + 1) s'.heap vs (chunkAccK (ks.zip ys)).2 ∧ I { s' with env := e, frames := F }) ∨
    ((chunkAccK (ks.zip ys)).2.all sel = false ∧
      ∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok (.ref "Array" h.length), s') ∧
        s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
        RunsAtF (h.length + 1) s'.heap vs ((chunkAccK (ks.zip ys)).2.takeWhile sel) ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap) := by
  let rs := (chunkAccK (ks.zip ys)).2
  rcases enumr_take_while_errStopsW hms (ValsOther.of_meth hf hmeth)
    (enumr_chunk_pack_errStopsGF (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey hstop hck) Y st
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

/-- `enumr_chunk_take_while_errStopsG` の、
キーが予約された Symbol の場合（RuntimeError の `chunkReservedError` で止まる）。 -/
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
        HeapUpd (fun j => h.length ≤ j) h s'.heap) :=
  enumr_chunk_take_while_errStopsG hms hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey (.reserved hkeyr hr) hck Y st I hst hIe
    hIh hIq hI0 hY

end SpinelSem
