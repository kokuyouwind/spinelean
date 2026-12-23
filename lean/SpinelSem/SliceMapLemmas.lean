import SpinelSem.ChunkMapLemmas
import SpinelSem.EnumrSelectLemmas
import SpinelSem.SliceEachLemmas

/-!
# `chunk_while`・`slice_when` の Enumerator の `map`・`select`・`reject`・`to_a` と、Enumerator の `filter_map`

docs/decisions/2026-12-03-slice-map.md。一般の仕様（`enumr_map_yieldsW`・`enumr_select_yieldsW` など）は
`%each_pack` が `ChunkYieldsW` を満たせば使える。`chunk_while`・`slice_when` の Enumerator の `%each_pack` がそれを満たすこと
（`enumr_slice_pack_yieldsF`・`enumr_slice_packF`。書き換えてよい番地 `W` つきで、渡す配列は新しい番地にある `sliceRF`）は
`SliceEachLemmas.lean` にあり、ここではそれを各メソッドの仕様にする。あわせて、Enumerator の `filter_map` の一般の仕様
（`enumr_filter_map_yieldsW`）と、その `chunk`・`chunk_while`・`slice_when` の場合を足す。

- `enumr_slice_map`・`enumr_slice_to_a`・`enumr_slice_select`・`enumr_slice_reject`: 区切りの配列を順に渡して集める
- `SliceAtF`: 配列の中身が区切りの列を表すこと（`j` 番目は番地 `lo` 以降の配列で、中身は `j` 番目の区切り）
- `enumr_filter_map_yieldsW`: ブロックの値が truthy なら、その値を結果の配列に足す
- `enumr_chunk_filter_map`・`enumr_slice_filter_map`: その `chunk`・`chunk_while`・`slice_when` の場合
-/

namespace SpinelSem

/-! ## `map`・`to_a`・`select`・`reject` -/

/-- `enumr_slice_map` の、Proc が真偽値以外も返してよい形: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。 -/
theorem enumr_slice_map_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool}
    (hms : NoDef ms "Enumerator#map&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (sliceRuns (sliceCut inv g) ys).length) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → sliceRF (h.length + 1) (sliceRuns (sliceCut inv g) ys) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length = (sliceRuns (sliceCut inv g) ys).length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J (sliceRuns (sliceCut inv g) ys).length vs s' :=
  enumr_map_yieldsW hms (ValsOther.of_meth hf hmeth (by cases inv <;> decide)) (enumr_slice_packF_v inv (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hfuel hcall)
    Y st J hst hJe hJh hJq hJ0 hY

/-- **`chunk_while`・`slice_when` の Enumerator の `map`**: 区切りの配列を順にブロックに渡し、ブロックの値を集めた新しい配列を返す。
Proc は状態を変えずに true / false を返し、ブロックはヒープの末尾に足すだけのもの。 `enumr_slice_map_v` の系にした（主張は変えていない）。 -/
theorem enumr_slice_map (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool}
    (hms : NoDef ms "Enumerator#map&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (sliceRuns (sliceCut inv g) ys).length) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → sliceRF (h.length + 1) (sliceRuns (sliceCut inv g) ys) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length = (sliceRuns (sliceCut inv g) ys).length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J (sliceRuns (sliceCut inv g) ys).length vs s' :=
  enumr_slice_map_v (inv := inv) (ms := ms) (k := k) (a := a) (w := w) (b := b) (p := p) (fs := fs) (c := c) (h := h) (ys := ys) (g := g) (hms := hms) (hms0 := hms0) (hms1 := hms1) (hms2 := hms2) (hf := hf) (hrecv := hrecv) (hmeth := hmeth) (hw := hw) (ha := ha) (hfuel := hfuel) (Y := Y) (st := st) (J := J) (hst := hst) (hJe := hJe) (hJh := hJh) (hJq := hJq) (hJ0 := hJ0) (hY := hY) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-- ヒープ `H` で、配列の中身 `vs` が区切りの列 `runs` を表す: `j` 番目は、番地 `lo` 以降にある配列で、中身は `j` 番目の区切り。 -/
def SliceAtF (lo : Nat) (H : Heap) (vs : List Value) (runs : List (List Value)) : Prop :=
  vs.length = runs.length ∧ ∀ j (hj : j < vs.length) (hj' : j < runs.length), ∃ q, vs[j] = .ref "Array" q ∧ lo ≤ q ∧
    arrGet H q = some runs[j]

theorem SliceAtF.append {lo : Nat} {H : Heap} {vs : List Value} {runs : List (List Value)}
    (h : SliceAtF lo H vs runs) (t : Heap) : SliceAtF lo (H ++ t) vs runs := by
  refine ⟨h.1, fun j hj hj' => ?_⟩
  obtain ⟨q, h1, h2, h3⟩ := h.2 j hj hj'
  exact ⟨q, h1, h2, arrGet_append_list h3 t⟩

theorem SliceAtF.set_lt {lo : Nat} {H : Heap} {vs : List Value} {runs : List (List Value)} {x : Nat}
    (h : SliceAtF lo H vs runs) (hx : x < lo) (o : HeapObj) : SliceAtF lo (H.set x o) vs runs := by
  refine ⟨h.1, fun j hj hj' => ?_⟩
  obtain ⟨q, h1, h2, h3⟩ := h.2 j hj hj'
  exact ⟨q, h1, h2, by rw [arrGet_set_ne (by omega)]; exact h3⟩

theorem SliceAtF.snoc {lo : Nat} {H : Heap} {vs : List Value} {runs rs : List (List Value)} {i : Nat} {v : Value}
    (h : SliceAtF lo H vs rs) (hv : sliceRF lo runs i H v) :
    SliceAtF lo H (vs ++ [v]) (rs ++ [runs[i]'(hv.1)]) := by
  obtain ⟨hi, q, h1, h2, h3⟩ := hv
  refine ⟨by simp [h.1], fun j hj hj' => ?_⟩
  by_cases hjl : j < vs.length
  · have hjr : j < rs.length := by rw [← h.1]; exact hjl
    obtain ⟨q', g1, g2, g3⟩ := h.2 j hjl hjr
    refine ⟨q', by rw [List.getElem_append_left hjl]; exact g1, g2, ?_⟩
    rw [List.getElem_append_left hjr]; exact g3
  · have hji : j = vs.length := by simp at hj; omega
    have hjr : j = rs.length := by rw [hji, h.1]
    refine ⟨q, ?_, h2, ?_⟩
    · rw [List.getElem_append_right (by omega)]; simp [hji, h1]
    · rw [List.getElem_append_right (by omega)]; simp [hjr, h3]

/-- `enumr_slice_to_a` の、Proc が真偽値以外も返してよい形: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。 -/
theorem enumr_slice_to_a_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {f : String} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool}
    (htgt : builtinEnumTarget? ("Enumerator#" ++ f) = some (enumMethod "Enumerator" f [] [] enumrToABody, false))
    (hms : NoDef ms ("Enumerator#" ++ f)) (hpc : ¬ ("Enumerator#" ++ f) = procCallName)
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x)
    (st : St) (hst : st.heap = h) :
    ∃ vs s', table ms (k + 5) ("Enumerator#" ++ f) [.ref "Enumerator" a] c st = (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ arrGet s'.heap h.length = some vs ∧
      SliceAtF (h.length + 1) s'.heap vs (sliceRuns (sliceCut inv g) ys) ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hpack := enumr_slice_packF_v inv (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hfuel hcall
  obtain ⟨vs, s', hrun, he, hvl, hva, hu, ho, hR⟩ := enumr_to_a_yieldsW htgt hms hpc hpack st
    (fun i vs s => s.out = st.out ∧ SliceAtF (h.length + 1) s.heap vs ((sliceRuns (sliceCut inv g) ys).take i)) hst
    (fun _ _ _ _ h => h) (fun _ _ _ t ⟨ho, hr⟩ => ⟨ho, hr.append t⟩) (fun _ _ _ o ⟨ho, hr⟩ => ⟨ho, hr.set_lt (by omega) o⟩)
    ⟨rfl, by simp [SliceAtF]⟩ (fun i hi vs s v ⟨ho, hr⟩ _ _ hv =>
      ⟨ho, by rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]; exact hr.snoc hv⟩)
  refine ⟨vs, s', hrun, he, ho, hva, ?_, hu⟩
  rwa [List.take_of_length_le (Nat.le_refl _)] at hR

/-- **`chunk_while`・`slice_when` の Enumerator の `to_a`・`entries`**: 区切りの配列を順に集めた新しい配列を返す。中身の配列は
呼び出しの中で新しく作ったもの（番地は `h.length` より後）。呼び出す前からある番地は変えない。 `enumr_slice_to_a_v` の系にした（主張は変えていない）。 -/
theorem enumr_slice_to_a (inv : Bool) {ms : Methods} {k a w b p : Nat} {f : String} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool}
    (htgt : builtinEnumTarget? ("Enumerator#" ++ f) = some (enumMethod "Enumerator" f [] [] enumrToABody, false))
    (hms : NoDef ms ("Enumerator#" ++ f)) (hpc : ¬ ("Enumerator#" ++ f) = procCallName)
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s))
    (st : St) (hst : st.heap = h) :
    ∃ vs s', table ms (k + 5) ("Enumerator#" ++ f) [.ref "Enumerator" a] c st = (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ arrGet s'.heap h.length = some vs ∧
      SliceAtF (h.length + 1) s'.heap vs (sliceRuns (sliceCut inv g) ys) ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap :=
  enumr_slice_to_a_v (inv := inv) (ms := ms) (k := k) (a := a) (w := w) (b := b) (p := p) (f := f) (fs := fs) (c := c) (h := h) (ys := ys) (g := g) (htgt := htgt) (hms := hms) (hpc := hpc) (hms0 := hms0) (hms1 := hms1) (hms2 := hms2) (hf := hf) (hrecv := hrecv) (hmeth := hmeth) (hw := hw) (ha := ha) (hfuel := hfuel) (st := st) (hst := hst) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-- `enumr_slice_select` の、Proc が真偽値以外も返してよい形: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。 -/
theorem enumr_slice_select_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {f : String} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool} {sel : List Value → Bool}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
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
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧
        v'.truthy = sel (sliceRuns (sliceCut inv g) ys)[i]) :
    ∃ vs s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      SliceAtF (h.length + 1) s'.heap vs ((sliceRuns (sliceCut inv g) ys).filter sel) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hpack := enumr_slice_packF_v inv (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hfuel hcall
  obtain ⟨vs, s', hrun, he, -, hva, hu, hI, hR⟩ := enumr_select_yieldsW htgt hms hpc hpack Y st
    (fun i vs s => I s ∧ SliceAtF (h.length + 1) s.heap vs (((sliceRuns (sliceCut inv g) ys).take i).filter sel)) hst
    (fun _ _ _ e ⟨hi, hr⟩ => ⟨hIe _ e hi, hr⟩) (fun _ _ _ t ⟨hi, hr⟩ => ⟨hIh _ t hi, hr.append t⟩)
    (fun _ _ _ o ⟨hi, hr⟩ => ⟨hIq _ o hi, hr.set_lt (by omega) o⟩)
    ⟨hI0, by simp [SliceAtF]⟩ (by
      intro i hi vs s v ⟨hIs, hr⟩ hus hlt hv
      obtain ⟨v', s', hy, he, ⟨t, ht⟩, hI', hg⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, he, ⟨t, ht⟩, hI', ?_⟩
      have hi2 : i < (sliceRuns (sliceCut inv g) ys).length := hi
      rw [ht, List.take_add_one, List.getElem?_eq_getElem hi2, Option.toList_some, List.filter_append]
      rw [hg]
      by_cases hgi : sel (sliceRuns (sliceCut inv g) ys)[i] = true
      · simp only [hgi, ite_true, List.filter_cons, List.filter_nil]
        exact (hr.snoc hv).append t
      · simp only [hgi, List.filter_cons, List.filter_nil]
        simpa using hr.append t)
  refine ⟨vs, s', hrun, he, hI, hva, ?_, hu⟩
  rwa [List.take_of_length_le (Nat.le_refl _)] at hR

/-- **`chunk_while`・`slice_when` の Enumerator の `select`・`filter`・`find_all`**: 区切りの配列のうち、ブロックの値が truthy に
なるものを順に集めた新しい配列を返す。ブロックの値の truthy かどうかは区切りごとに `sel` で決まり、ブロックは状態の不変条件 `I` を
保ち、ヒープの末尾に足すだけのものとする。 `enumr_slice_select_v` の系にした（主張は変えていない）。 -/
theorem enumr_slice_select (inv : Bool) {ms : Methods} {k a w b p : Nat} {f : String} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool} {sel : List Value → Bool}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s))
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (sliceRuns (sliceCut inv g) ys).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → sliceRF (h.length + 1) (sliceRuns (sliceCut inv g) ys) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧
        v'.truthy = sel (sliceRuns (sliceCut inv g) ys)[i]) :
    ∃ vs s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      SliceAtF (h.length + 1) s'.heap vs ((sliceRuns (sliceCut inv g) ys).filter sel) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap :=
  enumr_slice_select_v (inv := inv) (ms := ms) (k := k) (a := a) (w := w) (b := b) (p := p) (f := f) (fs := fs) (c := c) (h := h) (ys := ys) (g := g) (sel := sel) (htgt := htgt) (hms := hms) (hpc := hpc) (hms0 := hms0) (hms1 := hms1) (hms2 := hms2) (hf := hf) (hrecv := hrecv) (hmeth := hmeth) (hw := hw) (ha := ha) (hfuel := hfuel) (Y := Y) (st := st) (I := I) (hst := hst) (hIe := hIe) (hIh := hIh) (hIq := hIq) (hI0 := hI0) (hY := hY) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-- `enumr_slice_reject` の、Proc が真偽値以外も返してよい形: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。 -/
theorem enumr_slice_reject_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool} {sel : List Value → Bool}
    (hms : NoDef ms "Enumerator#reject&")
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
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧
        v'.truthy = sel (sliceRuns (sliceCut inv g) ys)[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      SliceAtF (h.length + 1) s'.heap vs ((sliceRuns (sliceCut inv g) ys).filter (fun r => !sel r)) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hpack := enumr_slice_packF_v inv (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hfuel hcall
  obtain ⟨vs, s', hrun, he, -, hva, hu, hI, hR⟩ := enumr_reject_yieldsW hms hpack Y st
    (fun i vs s => I s ∧ SliceAtF (h.length + 1) s.heap vs (((sliceRuns (sliceCut inv g) ys).take i).filter (fun r => !sel r)))
    hst
    (fun _ _ _ e ⟨hi, hr⟩ => ⟨hIe _ e hi, hr⟩) (fun _ _ _ t ⟨hi, hr⟩ => ⟨hIh _ t hi, hr.append t⟩)
    (fun _ _ _ o ⟨hi, hr⟩ => ⟨hIq _ o hi, hr.set_lt (by omega) o⟩)
    ⟨hI0, by simp [SliceAtF]⟩ (by
      intro i hi vs s v ⟨hIs, hr⟩ hus hlt hv
      obtain ⟨v', s', hy, he, ⟨t, ht⟩, hI', hg⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, he, ⟨t, ht⟩, hI', ?_⟩
      have hi2 : i < (sliceRuns (sliceCut inv g) ys).length := hi
      rw [ht, List.take_add_one, List.getElem?_eq_getElem hi2, Option.toList_some, List.filter_append]
      rw [hg]
      by_cases hgi : sel (sliceRuns (sliceCut inv g) ys)[i] = true
      · simp only [hgi, ite_true, List.filter_cons, List.filter_nil, Bool.not_true]
        simpa using hr.append t
      · simp only [hgi, List.filter_cons, List.filter_nil]
        simp at hgi
        simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
        exact (hr.snoc hv).append t)
  refine ⟨vs, s', hrun, he, hI, hva, ?_, hu⟩
  rwa [List.take_of_length_le (Nat.le_refl _)] at hR

/-- **`chunk_while`・`slice_when` の Enumerator の `reject`**: ブロックの値が truthy にならない区切りの配列を順に集めた新しい配列を返す。 `enumr_slice_reject_v` の系にした（主張は変えていない）。 -/
theorem enumr_slice_reject (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool} {sel : List Value → Bool}
    (hms : NoDef ms "Enumerator#reject&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s))
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (sliceRuns (sliceCut inv g) ys).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → sliceRF (h.length + 1) (sliceRuns (sliceCut inv g) ys) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧
        v'.truthy = sel (sliceRuns (sliceCut inv g) ys)[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      SliceAtF (h.length + 1) s'.heap vs ((sliceRuns (sliceCut inv g) ys).filter (fun r => !sel r)) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap :=
  enumr_slice_reject_v (inv := inv) (ms := ms) (k := k) (a := a) (w := w) (b := b) (p := p) (fs := fs) (c := c) (h := h) (ys := ys) (g := g) (sel := sel) (hms := hms) (hms0 := hms0) (hms1 := hms1) (hms2 := hms2) (hf := hf) (hrecv := hrecv) (hmeth := hmeth) (hw := hw) (ha := ha) (hfuel := hfuel) (Y := Y) (st := st) (I := I) (hst := hst) (hIe := hIe) (hIh := hIh) (hIq := hIq) (hI0 := hI0) (hY := hY) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-! ## Enumerator の `filter_map` -/

/-- Enumerator の `filter_map` の、値を1つ渡す Enumerator のときの本体（Enumerable の `filter_map` の `each` を `%each_pack` にしたもの）。 -/
def enumrFilterMapBodyP : Expr :=
  .ite .blockGiven (.seq (.assign enumR (.arr []))
    (.seq (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar]
      (.seq (.assign enumY (.yield [.var enumX])) (.ite (.var enumY) (enumPushE enumR (.var enumY)) .nil))) (.var enumR)))
    (enumrNewE "filter_map" .nil)

/-- Enumerator の `filter_map` の本体（覚えたメソッドの名前で分ける。docs/decisions/2026-12-08-enumerator-values.md）。 -/
def enumrFilterMapBody : Expr := enumrValsE enumrFilterMapBodyP

theorem builtinEnumTarget_enumrFilterMap :
    builtinEnumTarget? "Enumerator#filter_map&" =
      some (enumMethod "Enumerator" "filter_map" [] [] enumrFilterMapBody, true) := by
  kernel_rfl

/-- **enumr_filter_map_endW の、ブロックが決まった番地を書き換えてよい形**: ブロックは呼び出しの前からある番地 `W0` を書き換えてよい
（たとえば同じ Enumerator の `next` を呼ぶブロックは Enumerator の位置を書き換える）。`%each_pack` は `W0` と結果の配列（番地 `h.length`）を
書き換えてよい形で、呼ぶときの状態の前提 `P` のもとで値を渡すとする（`P` はヒープだけで決まる、結果の配列を作った直後に成り立つもの）。
`enumr_filter_map_endW`（`W0` が空で `P` が自明な形）はその系。`enumr_map_endWM` と同じ形。 -/
theorem enumr_filter_map_endWM {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#filter_map&") (hvo : ValsOther h a)
    {pack : Blk → St → Outcome Value}
    (hpk : pack = fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s)
    {W0 : Nat → Prop} {P : St → Prop}
    (hW0 : ∀ j, W0 j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then vs ++ [v'] else vs) s') :
    (ChunkYieldsW (fun j => W0 j ∨ j = h.length) pack P (h ++ [.arr []]) n R →
      ∃ vs s', table ms (k + 5) (blockName "Enumerator#filter_map") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok (.ref "Array" h.length), s') ∧
        s'.env = st.env ∧ vs.length ≤ n ∧ arrGet s'.heap h.length = some vs ∧
        HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J n vs s') ∧
    (∀ (cl m : String) (rv : Value), ChunkErrW (fun j => W0 j ∨ j = h.length) pack P (h ++ [.arr []]) n R (.exc cl m rv) →
      ∃ s', table ms (k + 5) (blockName "Enumerator#filter_map") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.error (.exc cl m rv), s') ∧
        HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ ∃ (vs : List Value) (e : Env) (F : List Env), J n vs { s' with env := e, frames := F }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrFilterMapBody.hasProcRet = false := by decide
  have hv := hvo.denote_eq
  rw [← hst] at hv
  have hv' : ∀ call body c' fr out, denote call (enumrValsE body) c'
      ⟨[("%block", .bool true), ("self", .ref "Enumerator" a)], out, st.heap, fr⟩ =
      denote call body c' ⟨[("%block", .bool true), ("self", .ref "Enumerator" a)], out, st.heap, fr⟩ :=
    fun call body c' fr out => hv _ _ _ _ (by simp [curRef, ctorKey, selfKey, List.lookup]) rfl
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrFilterMap]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [hpr, Methods.find?, withHomeO, enumrFilterMapBody, hv', enumrFilterMapBodyP, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    enumPushE, Methods.find?, Expr.hasProcRet, Expr.hasProcRetList,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, bindO]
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
  let WQ : Nat → Prop := fun j => W0 j ∨ j = st.heap.length
  have hq0 : ¬ W0 q := fun h => Nat.lt_irrefl _ (hW0 _ h)
  subst hpk
  refine ⟨fun hpack => ?_, fun cl m rv hpack => ?_⟩
  all_goals
    have hres := hpack
      (yieldBlkO [enumX] [enumX, enumY, cmpVar] ((do
          let __do_lift ← denoteArgs (table ms (k + 4)) [Expr.var enumX] >>= yieldM
          let __do_lift ← assign "%y" __do_lift
          let __do_lift ← var "%y"
          if __do_lift.truthy = true then do
              let __do_lift ← var "%r"
              let __do_lift_1 ← denoteArgs (table ms (k + 4)) [Expr.var enumY]
              dispatch (table ms (k + 4)) __do_lift "<<" __do_lift_1
            else pure Value.nil : RubyM Value) { c with blk := some Y }))
      (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) J' (hP _ rfl) (HeapUpd.refl _ _)
      (fun i s e ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ => ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJe _ _ _ e hJ⟩)
      (fun i s t ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ =>
        ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, arrGet_append_list h7 t, hJh _ _ _ t hJ⟩)
      hJ'0 (by
        intro i hi s v ⟨E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJs⟩ hus hR
        have hus' : HeapUpd (fun j => W0 j ∨ st.heap.length ≤ j) st.heap s.heap :=
          HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hus)
        have hJ1 : J i vs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs
        obtain ⟨v', s2, hY2, he2, hu2, hJ2⟩ := hY i hi vs _ v hJ1 hus' (arrGet_lt hva) hR
        have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
          rw [lookup_set_ne _ _ (by decide)]; exact hm
        have hr1 : ((E.set "%x" v).set "%y" v').lookup "%r" = .ref "Array" q := by
          rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr)]
        have hq2 : arrGet s2.heap q = some vs := hu2.arrGet hq0 hva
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
            simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, 
              yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self, hr0, dispatch_array, hpush, assign_run]
          · exact (hu2.mono (fun j hj => .inl hj)).trans (HeapUpd.set (W := WQ) (.inr rfl) _)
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
            simp [bindParams, yieldArgs_one, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, 
              yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self, assign_run]
          · exact hu2.mono (fun j hj => .inl hj)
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
  · obtain ⟨r, s', hrun, he', hu, E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ := hres
    have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [hr]
    refine ⟨vs, _, rfl, rfl, hvl, hva, ?_, ?_⟩
    · exact HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hu)
    · have := hJe _ _ _ st.env hJn
      simpa using this
  · obtain ⟨s', hrun, hu, e, F', E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ := hres
    have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [excFix_exc]
    refine ⟨_, rfl, HeapUpd.mono (fun j (hj : WQ j) => hj.imp id (fun hj => Nat.le_of_eq hj.symm)) ((HeapUpd.append _ _ _).trans hu), vs, e, F, by simpa [popFrameSt] using hJn⟩

/-- **Enumerator の `filter_map` の一般の仕様（2つの終わり方をまとめた形）**: `enumr_filter_map_yieldsW`（`%each_pack` が正常に終わる）と `enumr_filter_map_errW`
（`%each_pack` が `n` 個を渡したあと例外で止まる）を1つにまとめたもの。メソッドを開くところとブロック1回ぶんの議論は2つの場合で同じなので、
証明を共有する。`pack` は Enumerator の `%each_pack` の呼び出し（`hpk`）。前提の意味は `enumr_filter_map_yieldsW` の説明を見る。
ブロックが決まった番地を書き換えてよい形 `enumr_filter_map_endWM`の系。 -/
theorem enumr_filter_map_endW {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#filter_map&") (hvo : ValsOther h a)
    {pack : Blk → St → Outcome Value}
    (hpk : pack = fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs ++ [v'] else vs) s') :
    (ChunkYieldsW (· = h.length) pack (fun _ => True) (h ++ [.arr []]) n R →
      ∃ vs s', table ms (k + 5) (blockName "Enumerator#filter_map") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok (.ref "Array" h.length), s') ∧
        s'.env = st.env ∧ vs.length ≤ n ∧ arrGet s'.heap h.length = some vs ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J n vs s') ∧
    (∀ (cl m : String) (rv : Value), ChunkErrW (· = h.length) pack (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv) →
      ∃ s', table ms (k + 5) (blockName "Enumerator#filter_map") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.error (.exc cl m rv), s') ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ ∃ (vs : List Value) (e : Env) (F : List Env), J n vs { s' with env := e, frames := F }) := by
  have hY' : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => False ∨ h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v → ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd (fun _ => False) s.heap s'.heap ∧ J (i + 1) (if v'.truthy then vs ++ [v'] else vs) s' := by
    intro i hi vs s v hJ hu hl hR
    obtain ⟨v', s', h1, h2, ht, h4⟩ := hY i hi vs s v hJ (hu.mono (fun j hj => by simpa using hj)) hl hR
    exact ⟨v', s', h1, h2, heapUpd_false_iff.2 ht, h4⟩
  have hgen := enumr_filter_map_endWM hms hvo (W0 := fun _ => False) (P := fun _ => True) (hpk := hpk) (fun _ h => h.elim) (fun _ _ => trivial)
    Y st J hst hJe hJh hJq hJ0 hY'
  have hW : (fun j => False ∨ j = h.length) = (· = h.length) := by funext j; simp
  rw [hW] at hgen
  have hm : ∀ H, HeapUpd (fun j => False ∨ h.length ≤ j) h H → HeapUpd (fun j => h.length ≤ j) h H :=
    fun H hu => hu.mono (fun j hj => by simpa using hj)
  refine ⟨fun hpack => ?_, fun cl m rv hpack => ?_⟩
  · obtain ⟨vs, s', h1, h2, h3, h4, h5, h6⟩ := hgen.1 hpack
    exact ⟨vs, s', h1, h2, h3, h4, hm _ h5, h6⟩
  · obtain ⟨s', h1, h2, h3⟩ := hgen.2 cl m rv hpack
    exact ⟨s', h1, hm _ h2, h3⟩

/-- **Enumerator の `filter_map` の一般の仕様**: 番地 `a` の Enumerator の `%each_pack` が、結果の配列（番地 `h.length`）を
書き換えてよい形で `n` 個の値を順に渡すなら（`ChunkYieldsW`）、`filter_map { ... }` は新しい配列を作り、ブロックの値のうち
truthy なものを順に集めて返す。ブロックはヒープの末尾に足すだけで、不変条件 `J i vs` を、ブロックの値 `v'` が truthy なら
`J (i + 1) (vs ++ [v'])`、そうでなければ `J (i + 1) vs` に進めるものとする。 -/
theorem enumr_filter_map_yieldsW {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#filter_map&") (hvo : ValsOther h a)
    (hpack : ChunkYieldsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs ++ [v'] else vs) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#filter_map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length ≤ n ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J n vs s' :=
  (enumr_filter_map_endW hms hvo rfl Y st J hst hJe hJh hJq hJ0 hY).1 hpack

/-- **`chunk` の Enumerator の `filter_map`**: 区切り `[キー, 要素の配列]` を順にブロックに渡し、ブロックの値のうち truthy なものを
集めた新しい配列を返す。 -/
theorem enumr_chunk_filter_map {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms : NoDef ms "Enumerator#filter_map&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (chunkRuns (ks.zip ys)).length) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkRuns (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs ++ [v'] else vs) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#filter_map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length ≤ (chunkRuns (ks.zip ys)).length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J (chunkRuns (ks.zip ys)).length vs s' :=
  enumr_filter_map_yieldsW hms (ValsOther.of_meth hf hmeth) (enumr_chunk_packF (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hplain)
    Y st J hst hJe hJh hJq hJ0 hY

/-- `enumr_slice_filter_map` の、Proc が真偽値以外も返してよい形: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。 -/
theorem enumr_slice_filter_map_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool}
    (hms : NoDef ms "Enumerator#filter_map&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (sliceRuns (sliceCut inv g) ys).length) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → sliceRF (h.length + 1) (sliceRuns (sliceCut inv g) ys) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs ++ [v'] else vs) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#filter_map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length ≤ (sliceRuns (sliceCut inv g) ys).length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J (sliceRuns (sliceCut inv g) ys).length vs s' :=
  enumr_filter_map_yieldsW hms (ValsOther.of_meth hf hmeth (by cases inv <;> decide)) (enumr_slice_packF_v inv (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hfuel hcall)
    Y st J hst hJe hJh hJq hJ0 hY

/-- **`chunk_while`・`slice_when` の Enumerator の `filter_map`**: 区切りの配列を順にブロックに渡し、ブロックの値のうち truthy な
ものを集めた新しい配列を返す。 `enumr_slice_filter_map_v` の系にした（主張は変えていない）。 -/
theorem enumr_slice_filter_map (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool}
    (hms : NoDef ms "Enumerator#filter_map&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (sliceRuns (sliceCut inv g) ys).length) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → sliceRF (h.length + 1) (sliceRuns (sliceCut inv g) ys) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then vs ++ [v'] else vs) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#filter_map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length ≤ (sliceRuns (sliceCut inv g) ys).length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J (sliceRuns (sliceCut inv g) ys).length vs s' :=
  enumr_slice_filter_map_v (inv := inv) (ms := ms) (k := k) (a := a) (w := w) (b := b) (p := p) (fs := fs) (c := c) (h := h) (ys := ys) (g := g) (hms := hms) (hms0 := hms0) (hms1 := hms1) (hms2 := hms2) (hf := hf) (hrecv := hrecv) (hmeth := hmeth) (hw := hw) (ha := ha) (hfuel := hfuel) (Y := Y) (st := st) (J := J) (hst := hst) (hJe := hJe) (hJh := hJh) (hJq := hJq) (hJ0 := hJ0) (hY := hY) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

end SpinelSem
