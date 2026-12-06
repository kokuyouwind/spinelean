import SpinelSem.EnumSelfLemmas

/-!
# 段階109: `each` のブロックが例外で抜ける形と、Enumerator 自身を書き換えるブロックを渡す `map`

docs/decisions/2026-12-06-enum-stop-iter.md。

- `arr_enum_chunkStopsE`（`PartitionLemmas.lean`）: 配列の `each` の Enumerator の `each`・`%each_pack` は、ブロックが `break` だけでなく
  例外（たとえば同じ Enumerator の `next` が最後で起こす StopIteration）で抜けても、同じ失敗で終わる。段階108 の
  `arr_enum_chunkStopsW`（`break` だけの形）はその系
- `enumr_map_endWM`（`ChunkMapLemmas.lean`）: Enumerator の `map` の、ブロックが決まった番地を書き換えてよい形。段階63 の
  `enumr_map_endW`（ブロックはヒープの末尾に足すだけ）はその系
- `chunkYieldsW_of_chunkStopsW`: 止まらないブロックについては、`ChunkStopsW` から `ChunkYieldsW` が従う（前提 `P` つき）
- `enumr_arr_map_mut`: 配列の `each` の Enumerator の `map` は、ブロックが Enumerator 自身（`next` の位置）などを書き換えても、
  配列の要素を順にブロックに渡し、ブロックの値を集めた新しい配列を返す
-/

namespace SpinelSem

/-- 止まらないブロックについては、`ChunkStopsW` から `ChunkYieldsW` が従う（呼ぶときの状態の前提 `P` はそのまま）。 -/
theorem chunkYieldsW_of_chunkStopsW {W : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hp : ChunkStopsW W run P h n R) : ChunkYieldsW W run P h n R := by
  intro y st J hP hst hJe hJh hJ0 hy
  obtain ⟨r, s', hr, hc⟩ := hp y st J (fun _ _ => False) hP hst hJe hJh hJ0
    (fun i hi s v hJ hs hR => .inl (hy i hi s v hJ hs hR))
  rcases hc with ⟨v', rfl, he, hu, hJ⟩ | ⟨e, -, hf⟩
  · exact ⟨v', s', hr, he, hu, hJ⟩
  · exact hf.elim

/-- 配列の `each` の Enumerator（番地 `a`、配列は番地 `b`）の `%each_pack` は、ブロックが番地 `W0` と、呼び出し側が作った
結果の配列（番地 `h.length`）を書き換えても、配列の要素を順に渡して正常に終わる（ブロックが止まらなければ）。
`map`・`select`・`reject`・`filter_map` の当てはめで共有する。 -/
theorem arr_enum_packYieldsW {ms : Methods} {k a b : Nat} {ys : List Value} {c : Ctx} {h : Heap} {W0 : Nat → Prop}
    (hms : EnumrFree ms) (hbW : ¬ W0 b) (ha : arrGet h b = some ys)
    (hfuel : ys.length < c.fuel) :
    ChunkYieldsW (fun j => W0 j ∨ j = h.length)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => ArrEnumRecv s.heap a b) (h ++ [.arr []]) ys.length (seqR ys) := by
  have hbl : b < h.length := arrGet_lt ha
  exact chunkYieldsW_of_chunkStopsW
    (arr_enum_chunkStopsW (g := "Enumerator#%each_pack") (W := fun j => W0 j ∨ j = h.length) (ms := ms) (k := k + 2)
      (a := a) (b := b) (ys := ys) (c := c) (h := h ++ [.arr []]) (.inl rfl) hms
      (hms _ (by decide)) (fun h' => h'.elim hbW (by omega)) (arrGet_append_list ha _) hfuel)

/-- 段階111: Range の `each` の Enumerator の `%each_pack` は、ブロックが番地 `W0` と、呼び出し側が作った結果の配列
（番地 `h.length`）を書き換えても、Range の要素を順に渡して正常に終わる（ブロックが止まらなければ。`arr_enum_packYieldsW` の Range 版）。 -/
theorem range_enum_packYieldsW {ms : Methods} {k a : Nat} {lo up : Int} {x : Bool} {c : Ctx} {h : Heap} {W0 : Nat → Prop}
    (hms : EnumrFree ms) (hfuel : rangeLen lo up x < c.fuel) :
    ChunkYieldsW (fun j => W0 j ∨ j = h.length)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => EnumRecv s.heap a (.range lo up x)) (h ++ [.arr []]) (rangeVals lo up x).length (seqR (rangeVals lo up x)) :=
  chunkYieldsW_of_chunkStopsW (range_enum_chunkStopsW (k := k + 2) (.inl rfl) (hms _ (by decide)) hfuel)

theorem enumRecv_of_append {h : Heap} {a : Nat} {rv : Value} (hR : EnumRecv h a rv) :
    ∀ s : St, s.heap = h ++ [.arr []] → EnumRecv s.heap a rv := by
  intro s hs
  obtain ⟨fs, hf, h1, h2⟩ := hR
  exact ⟨fs, by rw [hs]; exact fieldsGet_append_list hf _, h1, h2⟩

theorem arrEnumRecv_of_append {h : Heap} {a b : Nat} (hR : ArrEnumRecv h a b) :
    ∀ s : St, s.heap = h ++ [.arr []] → ArrEnumRecv s.heap a b :=
  enumRecv_of_append hR

/-- **`each` の Enumerator の `map`（呼ぶときの状態の前提 `P` を問わない形）**（段階112）: `enumr_each_map_mut` の、Enumerator が覚えた受け手の前提を
`EnumRecv` から任意の `P` にした形。`%each_pack` の約束ごと `hpack` が `P` のもとで成り立てばよい（ArithmeticSequence は
`aseq_enum_packYieldsW` を渡す）。`enumr_each_map_mut` はその系。 -/
theorem enumr_pack_map_mut {ms : Methods} {k a : Nat} {P : St → Prop} {ys : List Value} {c : Ctx} {h : Heap} {W0 : Nat → Prop}
    (hms1 : NoDef ms "Enumerator#map&") (hW0 : ∀ j, W0 j → j < h.length) (hP : ∀ s : St, s.heap = h ++ [.arr []] → P s)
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
      ∃ v' s', Y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length = ys.length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J ys.length vs s' := by
  refine (enumr_map_endWM (W0 := W0) hms1 rfl hW0 hP Y st J hst hJe hJh hJq hJ0 ?_).1 hpack
  intro i hi vs s v hJ hu hl ⟨_, hv⟩
  subst hv
  exact hY i hi vs s hJ hu hl

/-- **`each` の Enumerator の `map`（ブロックが決まった番地を書き換えてよい形、受け手を問わない形）**（段階111）: 番地 `a` の
Enumerator が値 `rv` の `each` を覚えていて、その `%each_pack` が値の列 `ys` を順に渡すなら（`hpack`。配列は
`arr_enum_packYieldsW`、Range は `range_enum_packYieldsW`）、`e.map { ... }` は `ys` を順にブロックに渡し、ブロックの値を集めた
新しい配列（番地 `h.length`）を返す。ブロックは呼び出しの前からある番地 `W0` を書き換えてよい（Enumerator の番地 `a` を含めてよい）。 -/
theorem enumr_each_map_mut {ms : Methods} {k a : Nat} {rv : Value} {ys : List Value} {c : Ctx} {h : Heap} {W0 : Nat → Prop}
    (hms1 : NoDef ms "Enumerator#map&") (hW0 : ∀ j, W0 j → j < h.length) (hR : EnumRecv h a rv)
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
      ∃ v' s', Y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length = ys.length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J ys.length vs s' :=
  enumr_pack_map_mut hms1 hW0 (enumRecv_of_append hR) hpack Y st J hst hJe hJh hJq hJ0 hY

/-- **配列の `each` の Enumerator の `map`（ブロックが決まった番地を書き換えてよい形）**: 番地 `a` の Enumerator が番地 `b` の配列の
`each` を覚えていれば、`e.map { ... }` は配列の要素を順にブロックに渡し、ブロックの値を集めた新しい配列（番地 `h.length`）を返す。
ブロックは呼び出しの前からある番地 `W0` を書き換えてよい（Enumerator の番地 `a` を含めてよい。たとえばブロックの中の `e.next` が
位置を進める）。配列 `b` は書き換えない。`map` は覚えた配列を呼んだときに1回読むだけなので、`next` の位置によらず最初から回る。 -/
theorem enumr_arr_map_mut {ms : Methods} {k a b : Nat} {ys : List Value} {c : Ctx} {h : Heap} {W0 : Nat → Prop}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#map&") (hW0 : ∀ j, W0 j → j < h.length) (hbW : ¬ W0 b)
    (hR : ArrEnumRecv h a b) (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (hi : i < ys.length) vs s, J i vs s → HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s.heap →
      h.length < s.heap.length →
      ∃ v' s', Y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length = ys.length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => W0 j ∨ h.length ≤ j) h s'.heap ∧ J ys.length vs s' :=
  enumr_each_map_mut hms1 hW0 hR (arr_enum_packYieldsW (k := k) hms hbW ha hfuel) Y st J hst hJe hJh hJq hJ0 hY

end SpinelSem
