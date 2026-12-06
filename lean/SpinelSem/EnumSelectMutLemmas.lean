import SpinelSem.EnumStopIterLemmas
import SpinelSem.SliceMapLemmas

/-!
# 段階110: Enumerator 自身を書き換えるブロックを渡す `select`・`reject`・`filter_map`

docs/decisions/2026-12-06-enum-self-select.md。

- `enumr_select_endWM`・`enumr_reject_endWM`（`EnumrSelectLemmas.lean`）と `enumr_filter_map_endWM`（`SliceMapLemmas.lean`）:
  Enumerator の `select`・`reject`・`filter_map` の、ブロックが決まった番地を書き換えてよい形。段階109 の `enumr_map_endWM` と同じ形で、
  段階64・65 の `*_endW`（ブロックはヒープの末尾に足すだけ）はその系
- `arr_enum_packYieldsW`（`EnumStopIterLemmas.lean`）: 配列の `each` の Enumerator の `%each_pack` は、ブロックが Enumerator 自身などを
  書き換えても配列の要素を順に渡す（`map`・`select`・`reject`・`filter_map` の当てはめで共有する）
- `enumr_arr_select_mut`・`enumr_arr_reject_mut`・`enumr_arr_filter_map_mut`: 配列の `each` の Enumerator の `select`・`reject`・
  `filter_map` は、ブロックが Enumerator 自身（`next` の位置）などを書き換えても、配列の要素を順にブロックに渡す
- 段階111（docs/decisions/2026-12-06-enum-range-self.md）: 受け手を問わない形 `enumr_each_select_mut`・`enumr_each_reject_mut`・
  `enumr_each_filter_map_mut`（`%each_pack` の約束ごと `hpack` を前提にとる）。配列の形はその系で、Range は `range_enum_packYieldsW` を渡す
-/

namespace SpinelSem

/-- **Enumerator の `select`（呼ぶときの状態の前提 `P` を問わない形）**（段階112）: `enumr_each_select_mut` の、Enumerator が覚えた受け手の前提を
`EnumRecv` から任意の `P` にした形。`%each_pack` の約束ごと `hpack` が `P` のもとで成り立てばよい（ArithmeticSequence は
`aseq_enum_packYieldsW` を渡す）。`enumr_each_select_mut` はその系。 -/
theorem enumr_pack_select_mut {ms : Methods} {k a : Nat} {P : St → Prop} {f : String} {ys : List Value} {c : Ctx} {h : Heap} {W0 : Nat → Prop}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms1 : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
    (hW0 : ∀ j, W0 j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (hpack : ChunkYieldsW (fun j => W0 j ∨ j = h.length)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.arr []]) ys.length (seqR ys))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (hi : i < ys.length) vs s, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap →
      h.length < s.heap.length →
      ∃ v' s', Y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then vs ++ [ys[i]] else vs) s') :
    ∃ vs s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length ≤ ys.length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J ys.length vs s' := by
  refine (enumr_select_endWM htgt hms1 hpc rfl (W0 := W0) hW0 hP Y st J hst hJe hJh hJq hJ0
    ?_).1 hpack
  intro i hi vs s v hJ hu hl ⟨_, hv⟩
  subst hv
  exact hY i hi vs s hJ hu hl

/-- **`each` の Enumerator の `select`・`filter`・`find_all`（ブロックが決まった番地を書き換えてよい形）**: 番地 `a` の
Enumerator が値 `rv` の `each` を覚えていて、その `%each_pack` が値の列 `ys` を順に渡すなら（`hpack`。配列は
`arr_enum_packYieldsW`、Range は `range_enum_packYieldsW`）、`e.select { ... }` は `ys` を順にブロックに渡し、ブロックの値が truthy な
値を集めた新しい配列（番地 `h.length`）を返す。ブロックは呼び出しの前からある番地 `W0` を書き換えてよい（Enumerator の番地 `a` を
含めてよい。たとえばブロックの中の `e.next` が位置を進める）。段階111。 -/
theorem enumr_each_select_mut {ms : Methods} {k a : Nat} {rv : Value} {f : String} {ys : List Value} {c : Ctx} {h : Heap} {W0 : Nat → Prop}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms1 : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
    (hW0 : ∀ j, W0 j → j < h.length) (hR : EnumRecv h a rv)
    (hpack : ChunkYieldsW (fun j => W0 j ∨ j = h.length)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => EnumRecv s.heap a rv) (h ++ [.arr []]) ys.length (seqR ys))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (hi : i < ys.length) vs s, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap →
      h.length < s.heap.length →
      ∃ v' s', Y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then vs ++ [ys[i]] else vs) s') :
    ∃ vs s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length ≤ ys.length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J ys.length vs s' :=
  enumr_pack_select_mut htgt hms1 hpc hW0 (enumRecv_of_append hR) hpack Y st J hst hJe hJh hJq hJ0 hY

/-- **配列の `each` の Enumerator の `select`・`filter`・`find_all`（ブロックが決まった番地を書き換えてよい形）**: 番地 `a` の
Enumerator が番地 `b` の配列の `each` を覚えていれば、`e.select { ... }` は配列の要素を順にブロックに渡し、ブロックの値が truthy な
要素を集めた新しい配列（番地 `h.length`）を返す。ブロックは呼び出しの前からある番地 `W0` を書き換えてよい（Enumerator の番地 `a` を
含めてよい。たとえばブロックの中の `e.next` が位置を進める）。配列 `b` は書き換えない。
`enumr_each_select_mut` の配列の場合。 -/
theorem enumr_arr_select_mut {ms : Methods} {k a b : Nat} {f : String} {ys : List Value} {c : Ctx} {h : Heap} {W0 : Nat → Prop}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms1 : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
    (hms : EnumrFree ms) (hW0 : ∀ j, W0 j → j < h.length) (hbW : ¬ W0 b)
    (hR : ArrEnumRecv h a b) (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (hi : i < ys.length) vs s, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap →
      h.length < s.heap.length →
      ∃ v' s', Y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then vs ++ [ys[i]] else vs) s') :
    ∃ vs s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length ≤ ys.length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J ys.length vs s' :=
  enumr_each_select_mut htgt hms1 hpc hW0 hR (arr_enum_packYieldsW (k := k) hms hbW ha hfuel) Y st J hst hJe hJh hJq hJ0 hY

/-- **Enumerator の `reject`（呼ぶときの状態の前提 `P` を問わない形）**（段階112）: `enumr_each_reject_mut` の、Enumerator が覚えた受け手の前提を
`EnumRecv` から任意の `P` にした形。`%each_pack` の約束ごと `hpack` が `P` のもとで成り立てばよい（ArithmeticSequence は
`aseq_enum_packYieldsW` を渡す）。`enumr_each_reject_mut` はその系。 -/
theorem enumr_pack_reject_mut {ms : Methods} {k a : Nat} {P : St → Prop} {ys : List Value} {c : Ctx} {h : Heap} {W0 : Nat → Prop}
    (hms1 : NoDef ms "Enumerator#reject&")
    (hW0 : ∀ j, W0 j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (hpack : ChunkYieldsW (fun j => W0 j ∨ j = h.length)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.arr []]) ys.length (seqR ys))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (hi : i < ys.length) vs s, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap →
      h.length < s.heap.length →
      ∃ v' s', Y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then vs else vs ++ [ys[i]]) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length ≤ ys.length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J ys.length vs s' := by
  refine (enumr_reject_endWM hms1 rfl (W0 := W0) hW0 hP Y st J hst hJe hJh hJq hJ0
    ?_).1 hpack
  intro i hi vs s v hJ hu hl ⟨_, hv⟩
  subst hv
  exact hY i hi vs s hJ hu hl

/-- **`each` の Enumerator の `reject`（ブロックが決まった番地を書き換えてよい形）**: `enumr_each_select_mut` の `reject` 版（段階111）。
ブロックの値が truthy でない値を集めた新しい配列を返す。 -/
theorem enumr_each_reject_mut {ms : Methods} {k a : Nat} {rv : Value} {ys : List Value} {c : Ctx} {h : Heap} {W0 : Nat → Prop}
    (hms1 : NoDef ms "Enumerator#reject&")
    (hW0 : ∀ j, W0 j → j < h.length) (hR : EnumRecv h a rv)
    (hpack : ChunkYieldsW (fun j => W0 j ∨ j = h.length)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => EnumRecv s.heap a rv) (h ++ [.arr []]) ys.length (seqR ys))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (hi : i < ys.length) vs s, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap →
      h.length < s.heap.length →
      ∃ v' s', Y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then vs else vs ++ [ys[i]]) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length ≤ ys.length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J ys.length vs s' :=
  enumr_pack_reject_mut hms1 hW0 (enumRecv_of_append hR) hpack Y st J hst hJe hJh hJq hJ0 hY

/-- **配列の `each` の Enumerator の `reject`（ブロックが決まった番地を書き換えてよい形）**: `enumr_arr_select_mut` の `reject` 版。
ブロックの値が truthy でない要素を集めた新しい配列を返す。 -/
theorem enumr_arr_reject_mut {ms : Methods} {k a b : Nat} {ys : List Value} {c : Ctx} {h : Heap} {W0 : Nat → Prop}
    (hms1 : NoDef ms "Enumerator#reject&")
    (hms : EnumrFree ms) (hW0 : ∀ j, W0 j → j < h.length) (hbW : ¬ W0 b)
    (hR : ArrEnumRecv h a b) (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (hi : i < ys.length) vs s, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap →
      h.length < s.heap.length →
      ∃ v' s', Y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then vs else vs ++ [ys[i]]) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length ≤ ys.length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J ys.length vs s' :=
  enumr_each_reject_mut hms1 hW0 hR (arr_enum_packYieldsW (k := k) hms hbW ha hfuel) Y st J hst hJe hJh hJq hJ0 hY

/-- **Enumerator の `filter_map`（呼ぶときの状態の前提 `P` を問わない形）**（段階112）: `enumr_each_filter_map_mut` の、Enumerator が覚えた受け手の前提を
`EnumRecv` から任意の `P` にした形。`%each_pack` の約束ごと `hpack` が `P` のもとで成り立てばよい（ArithmeticSequence は
`aseq_enum_packYieldsW` を渡す）。`enumr_each_filter_map_mut` はその系。 -/
theorem enumr_pack_filter_map_mut {ms : Methods} {k a : Nat} {P : St → Prop} {ys : List Value} {c : Ctx} {h : Heap} {W0 : Nat → Prop}
    (hms1 : NoDef ms "Enumerator#filter_map&")
    (hW0 : ∀ j, W0 j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
    (hpack : ChunkYieldsW (fun j => W0 j ∨ j = h.length)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.arr []]) ys.length (seqR ys))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (hi : i < ys.length) vs s, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap →
      h.length < s.heap.length →
      ∃ v' s', Y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then vs ++ [v'] else vs) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#filter_map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length ≤ ys.length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J ys.length vs s' := by
  refine (enumr_filter_map_endWM hms1 rfl (W0 := W0) hW0 hP Y st J hst hJe hJh hJq hJ0
    ?_).1 hpack
  intro i hi vs s v hJ hu hl ⟨_, hv⟩
  subst hv
  exact hY i hi vs s hJ hu hl

/-- **`each` の Enumerator の `filter_map`（ブロックが決まった番地を書き換えてよい形）**: `enumr_each_select_mut` の
`filter_map` 版（段階111）。ブロックの値のうち truthy なものを集めた新しい配列を返す。 -/
theorem enumr_each_filter_map_mut {ms : Methods} {k a : Nat} {rv : Value} {ys : List Value} {c : Ctx} {h : Heap} {W0 : Nat → Prop}
    (hms1 : NoDef ms "Enumerator#filter_map&")
    (hW0 : ∀ j, W0 j → j < h.length) (hR : EnumRecv h a rv)
    (hpack : ChunkYieldsW (fun j => W0 j ∨ j = h.length)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => EnumRecv s.heap a rv) (h ++ [.arr []]) ys.length (seqR ys))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (hi : i < ys.length) vs s, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap →
      h.length < s.heap.length →
      ∃ v' s', Y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then vs ++ [v'] else vs) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#filter_map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length ≤ ys.length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J ys.length vs s' :=
  enumr_pack_filter_map_mut hms1 hW0 (enumRecv_of_append hR) hpack Y st J hst hJe hJh hJq hJ0 hY

/-- **配列の `each` の Enumerator の `filter_map`（ブロックが決まった番地を書き換えてよい形）**: `enumr_arr_select_mut` の
`filter_map` 版。ブロックの値のうち truthy なものを集めた新しい配列を返す。 -/
theorem enumr_arr_filter_map_mut {ms : Methods} {k a b : Nat} {ys : List Value} {c : Ctx} {h : Heap} {W0 : Nat → Prop}
    (hms1 : NoDef ms "Enumerator#filter_map&")
    (hms : EnumrFree ms) (hW0 : ∀ j, W0 j → j < h.length) (hbW : ¬ W0 b)
    (hR : ArrEnumRecv h a b) (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (hi : i < ys.length) vs s, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap →
      h.length < s.heap.length →
      ∃ v' s', Y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then vs ++ [v'] else vs) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#filter_map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length ≤ ys.length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J ys.length vs s' :=
  enumr_each_filter_map_mut hms1 hW0 hR (arr_enum_packYieldsW (k := k) hms hbW ha hfuel) Y st J hst hJe hJh hJq hJ0 hY

end SpinelSem
