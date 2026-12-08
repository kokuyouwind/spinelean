import SpinelSem.DropWhileLemmas

/-!
# `chunk`・`chunk_while`・`slice_when` の Enumerator の `take_while`

docs/decisions/2026-12-03-chunk-take-while.md。Enumerator の `take_while`（`enumr_take_while_stopsW`）は、ブロックの値が
truthy でない値が来たら `break` で `%each_pack` を抜ける。`chunk` などの Enumerator の `%each_pack` は、組の配列の `%chunk_y` を経て
`%chunk_p` の中の `each` から区切りを渡すので、`break` はその3段を素通りして抜ける。そのこと（途中で止まりうる形 `PackStopsW` が
受け渡しの段で保たれること）は `YieldProtocol.lean` の `chunkStopsW_fwd`・`packStopsW_layer` が示し、`%each_pack` の仕様は
`ChunkEachLemmas.lean` の `enumr_chunk_packS`・`SliceEachLemmas.lean` の `enumr_slice_packS_v` にある。ここには、それを使う
`take_while` の仕様を置く。

- `enumr_take_while_sel`: **Enumerator の `take_while` の、ブロックの値が渡す値ごとに決まる場合**（`rs.takeWhile sel`）
- `enumr_chunk_take_while`・`enumr_slice_take_while_v`: **`chunk`・`chunk_while`・`slice_when` の Enumerator の `take_while`**

返す区切りの中身を言うのに使う区切りの極大性（両どなりで切れている形 `sliceRuns_maximal`）は `SliceRunLemmas.lean` にある。
-/

namespace SpinelSem


/-! ## Enumerator の `take_while` の、ブロックの値が渡す値ごとに決まる場合 -/

theorem takeWhile_eq_take_of {α : Type} {p : α → Bool} {xs : List α} {i : Nat} (hi : i ≤ xs.length)
    (ha : (xs.take i).all p = true) (hn : ∀ h : i < xs.length, p xs[i] = false) : xs.takeWhile p = xs.take i := by
  rw [← take_takeWhile_length p xs, takeWhile_length_of_take hi ha hn]

/-- **Enumerator の `take_while` の、ブロックの値が渡す値ごとに決まる場合**: `%each_pack` が `rs` の各要素を表す値を順に渡し
（`R i`）、途中で `break` で抜けてよく（`PackStopsW`）、ブロックの値の真偽が `sel rs[i]` なら、結果の配列の中身は
`rs.takeWhile sel` を表す（`P`）。`P` の条件は `enumr_drop_while_sel` と同じ。ブロックは状態の不変条件 `I` を保ち、ヒープの末尾に
足すだけで、`frames` の長さを変えないものとする。 -/
theorem enumr_take_while_sel {α : Type} {ms : Methods} {k a : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (rs : List α) (sel : α → Bool) (P : Heap → List Value → List α → Prop)
    (hms : NoDef ms "Enumerator#take_while&") (hvo : ValsOther h a)
    (hpack : PackStopsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (h ++ [.arr []]) rs.length R)
    (hPa : ∀ H vs l (t : Heap), P H vs l → P (H ++ t) vs l)
    (hPq : ∀ H vs l (o : HeapObj), P H vs l → P (H.set h.length o) vs l)
    (hP0 : ∀ H, P H [] [])
    (hPs : ∀ i (hi : i < rs.length) H vs l v, P H vs l → R i H v → P H (vs ++ [v]) (l ++ [rs[i]]))
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < rs.length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        I s' ∧ v'.truthy = sel rs[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧ P s'.heap vs (rs.takeWhile sel) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  obtain ⟨vs, s', hrun, he, hva, hu, hcase⟩ := enumr_take_while_stopsW hms hvo hpack Y st
    (fun i vs s => I s ∧ (rs.take i).all sel = true ∧ P s.heap vs (rs.take i))
    (fun vs s => I s ∧ P s.heap vs (rs.takeWhile sel)) hst
    (fun _ _ _ e ⟨hi, hd, hp⟩ => ⟨hIe _ e hi, hd, hp⟩)
    (fun _ _ _ t ⟨hi, hd, hp⟩ => ⟨hIh _ t hi, hd, hPa _ _ _ t hp⟩)
    (fun _ _ _ o ⟨hi, hd, hp⟩ => ⟨hIq _ o hi, hd, hPq _ _ _ o hp⟩)
    (fun _ _ e ⟨hi, hp⟩ => ⟨hIe _ e hi, hp⟩)
    ⟨hI0, by simp, by simpa using hP0 st.heap⟩
    (by
      intro i hi vs s v ⟨hIs, hall, hp⟩ hus hlt hv
      obtain ⟨v', s', hy, he, hf, ⟨t, ht⟩, hI', hg⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, he, hf, ⟨t, ht⟩, ?_⟩
      by_cases hvt : v'.truthy = true
      · simp only [hvt, ite_true]
        rw [hvt] at hg
        refine ⟨hI', take_all_succ hi hall hg.symm, ?_⟩
        rw [ht, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
        exact hPa _ _ _ t (hPs i hi _ _ _ v hp hv)
      · simp only [hvt, Bool.false_eq_true, ite_false]
        have hsel : sel rs[i] = false := by rw [← hg]; simpa using hvt
        refine ⟨hI', ?_⟩
        rw [takeWhile_eq_take_of (Nat.le_of_lt hi) hall (fun _ => hsel), ht]
        exact hPa _ _ _ t hp)
  have hfin : I s' ∧ P s'.heap vs (rs.takeWhile sel) := by
    rcases hcase with ⟨hI, hall, hp⟩ | hS
    · refine ⟨hI, ?_⟩
      rw [takeWhile_eq_take_of (Nat.le_refl _) hall (fun h => absurd h (Nat.lt_irrefl _))]
      exact hp
    · exact hS
  exact ⟨vs, s', hrun, he, hfin.1, hva, hfin.2, hu⟩

/-- **`chunk` の Enumerator の `take_while`**: 区切り `[キー, 要素の配列]` を順にブロックに渡し、ブロックの値の真偽 `sel`
（区切りごとに決まる）が truthy なあいだの区切りを集め、truthy でない区切りが来たらそこで止めた新しい配列を返す
（`(chunkRuns (ks.zip ys)).takeWhile sel`）。中身の配列は呼び出しの中で新しく作ったもの。 -/
theorem enumr_chunk_take_while {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {sel : Value × List Value → Bool}
    (hms : NoDef ms "Enumerator#take_while&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (chunkRuns (ks.zip ys)).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkRuns (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        I s' ∧ v'.truthy = sel (chunkRuns (ks.zip ys))[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      RunsAtF (h.length + 1) s'.heap vs ((chunkRuns (ks.zip ys)).takeWhile sel) ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap :=
  enumr_take_while_sel _ sel (RunsAtF (h.length + 1)) hms (ValsOther.of_meth hf hmeth)
    (enumr_chunk_packS (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hplain)
    (fun _ _ _ t hr => hr.append t) (fun _ _ _ o hr => hr.set_lt (by omega) o) (fun _ => by simp [RunsAtF])
    (fun _ _ _ _ _ _ hr hv => hr.snoc hv) Y st I hst hIe hIh hIq hI0 hY


/-! ## `chunk_while`・`slice_when` の Enumerator の `take_while` -/

/-- **`chunk_while`・`slice_when` の Enumerator の `take_while`**（Proc の値は真偽だけを使う）: 区切りの配列を順にブロックに渡し、
ブロックの値の真偽 `sel`（区切りごとに決まる）が truthy なあいだの区切りを集め、truthy でない区切りが来たらそこで止めた新しい配列を
返す（`(sliceRuns (sliceCut inv g) ys).takeWhile sel`）。 -/
theorem enumr_slice_take_while_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool} {sel : List Value → Bool}
    (hms : NoDef ms "Enumerator#take_while&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (sliceRuns (sliceCut inv g) ys).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → sliceRF (h.length + 1) (sliceRuns (sliceCut inv g) ys) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        I s' ∧ v'.truthy = sel (sliceRuns (sliceCut inv g) ys)[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      SliceAtF (h.length + 1) s'.heap vs ((sliceRuns (sliceCut inv g) ys).takeWhile sel) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap :=
  enumr_take_while_sel _ sel (SliceAtF (h.length + 1)) hms (ValsOther.of_meth hf hmeth (by cases inv <;> decide))
    (enumr_slice_packS_v inv (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hfuel hcall)
    (fun _ _ _ t hr => hr.append t) (fun _ _ _ o hr => hr.set_lt (by omega) o) (fun _ => by simp [SliceAtF])
    (fun _ _ _ _ _ _ hr hv => hr.snoc hv) Y st I hst hIe hIh hIq hI0 hY


end SpinelSem
