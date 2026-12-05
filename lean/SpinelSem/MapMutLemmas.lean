import SpinelSem.MapWithIndexLemmas

/-!
# 段階107: 元の配列を書き換えるブロックを渡す `map`

docs/decisions/2026-12-06-map-mutating.md。組み込みの `Array#map` は毎回いまの配列の長さを読み直す（CRuby の `rb_ary_collect`。
意味論の `arrNext` も同じ）。そこで、ブロックが受け手の配列を縮めれば早く終わり、伸ばせば長く続く。段階106 までの `map` の補題は
配列が書き換わらないこと（`¬ W b`）を前提にしていた。

- `map_arr_valsD`: **ブロックつきの `Array#map` の一般の仕様（元の配列が書き換わりうる形）**
- `wi_core_mapsD`・`enumr_with_index_mapsD`: `with_index(o)` の本体と、ブロックつきの `with_index(o)` の一般の仕様（`PackMapsD` の形）
- `arr_map_with_indexD`・`arr_map_with_index0D`: `xs.map.with_index(o) { |x, i| ... }` と `xs.map.with_index { |x, i| ... }`
  （ブロックが `xs` を書き換えてよい形。`enumr_with_index0_mapsD` は引数を省いた `with_index`）

繰り返しの補題 `blockLoop_valsD`、約束ごと `PackMapsD`、配列の `map` の Enumerator の当てはめ `arr_map_packMapsD` は
`MapWithIndexLemmas.lean` にある（段階106 の `blockLoop_arr_valsL`・`arr_map_packMapsW` はその系）。
-/

namespace SpinelSem

/-- **ブロックつきの `Array#map`（元の配列が書き換わりうる形）**: 不変条件 `I vs`（`vs` はそれまでのブロックの値の列）のもとで、
いまの配列 `b` に `vs.length` 番目がなければ終わり、あれば `vs.length < N` で、ブロックがその要素を受けて値 `w` を返し
`I (vs ++ [w])` に進める。そのとき `map` は値の列 `vs`（長さ `N` 以下）の新しい配列をヒープの末尾に置いてその番地を返し、
そのときの配列 `b` には `vs.length` 番目がない（長さが `vs.length` 以下）。ブロックは配列 `b` を書き換えてよい。 -/
theorem map_arr_valsD {mode : IntMode} {blk : List Value → St → Outcome Value} {b N bound : Nat} {st : St}
    (I : List Value → St → Prop)
    (hstep : ∀ vs s, I vs s → arrAt b vs.length s.heap = none ∨
      (vs.length < N ∧ ∀ v, arrAt b vs.length s.heap = some v → ∃ w s', blk [v] s = (.ok w, s') ∧ I (vs ++ [w]) s'))
    (hbound : N < bound) (h0 : I [] st) :
    ∃ vs s', blockSendO mode blk bound (.ref "Array" b) "map" [] st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
      vs.length ≤ N ∧ arrAt b vs.length s'.heap = none ∧ I vs s' := by
  obtain ⟨ws, s', h, hl, hd, hI⟩ := blockLoop_valsD (next := arrNext b) (N := N) I
    (fun vs s hs => by simpa only [arrNext_eq_arrAt] using hstep vs s hs) bound [] st (by simpa using hbound) (by simp) h0
  simp only [List.nil_append, List.length_nil, arrNext_eq_arrAt] at h hl hd hI
  exact ⟨ws, s', by simp only [blockSendO, h, catchBrkO_ok, allocO], hl, hd, hI⟩

/-- **`with_index`・`each_with_index` の本体の繰り返し（次の値を読み直す形）**: `wi_core_mapsW` の `PackMapsD` 版。 -/
theorem wi_core_mapsD {ms : Methods} {k a N : Nat} {c : Ctx} {W : Nat → Prop} {h : Heap} {nx : Nat → Heap → Option Value}
    {o : Int} (hfit : ∀ j : Nat, j ≤ N → Fits c.mode (o + j))
    (hpack : PackMapsD W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h N nx)
    (Y : Blk) (st : St) (E1 : Env) (hE1 : WiFrame o 0 E1)
    (J : List Value → St → Prop) (hst : HeapUpd W h st.heap)
    (hJe : ∀ vs s (e : Env), J vs s → J vs { s with env := e })
    (hJh : ∀ vs s (t : Heap), J vs s → J vs { s with heap := s.heap ++ t })
    (hJ0 : J [] st)
    (hY : ∀ vs s, J vs s → HeapUpd W h s.heap → nx vs.length s.heap = none ∨
      (vs.length < N ∧ ∀ v, nx vs.length s.heap = some v →
        ∃ w s', Y [v, .int (o + vs.length)] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧
          J (vs ++ [w]) s')) :
    ∃ vs s', callBlockO (table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
        { c with blk := some (yieldBlkO [enumX] [enumX, enumY, cmpVar]
          (denote (table ms (k + 4)) wiBodyE { c with blk := some Y })) })
        (St.mk E1 st.out st.heap st.frames) =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
        vs.length ≤ N ∧ nx vs.length s'.heap = none ∧ HeapUpd W h s'.heap ∧ J vs s' := by
  let J' : List Value → St → Prop := fun vs s => ∃ E F, s.frames = E :: F ∧ WiFrame o vs.length E ∧ J vs { s with frames := F }
  have hJ'0 : J' [] (St.mk E1 st.out st.heap (E1 :: st.frames)) :=
    ⟨E1, st.frames, rfl, hE1, by simpa using hJe _ _ E1 hJ0⟩
  obtain ⟨vs, s', hrun, hlen, hd, -, hu, E, F, hF, -, hJn⟩ := hpack _ (St.mk E1 st.out st.heap (E1 :: st.frames)) J' hst
    (fun _ s e ⟨E, F, hF, h1, hJ⟩ => ⟨E, F, hF, h1, hJe _ _ e hJ⟩)
    (fun _ s t ⟨E, F, hF, h1, hJ⟩ => ⟨E, F, hF, h1, hJh _ _ t hJ⟩)
    hJ'0 (by
      intro vs s ⟨E, F, hF, hE, hJs⟩ hus
      cases hx : nx vs.length s.heap with
      | none => exact .inl rfl
      | some v =>
        rcases hY vs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } (hJe _ _ _ hJs) hus with
          hd | ⟨hl, hY'⟩
        · simp only at hd; rw [hx] at hd; cases hd
        · refine .inr ⟨hl, fun v' hv' => ?_⟩
          obtain rfl := Option.some.inj hv'
          obtain ⟨w, s2, hY2, he2, hu2, hJ2⟩ := hY' v hx
          have hfi : Fits c.mode (o + vs.length + 1) := by
            have := hfit (vs.length + 1) (by omega); simpa [Int.add_assoc] using this
          obtain ⟨E', hrun, hE'⟩ := wiBody_ok (ms := ms) (k := k) hfi hF hE hY2 (by simpa using he2)
          refine ⟨w, _, hrun, rfl, hu2, E', s2.frames, rfl, by simpa using hE', ?_⟩
          simpa using hJe _ _ s.env hJ2)
  have hcb := callBlockO_ok (st := St.mk E1 st.out st.heap st.frames) hrun hF
  exact ⟨vs, { s' with env := E, frames := F }, hcb, hlen, hd, hu, by simpa using hJe _ _ E hJn⟩

/-- **ブロックつきの Enumerator の `with_index(o)`（次の値を読み直す形）**: `enumr_with_index_mapsW` の `PackMapsD` 版。結果は、
ブロックが返した値の列 `vs`（長さ `N` 以下）の新しい配列で、そのときのヒープでは次の値がない。 -/
theorem enumr_with_index_mapsD {ms : Methods} {k a N : Nat} {c : Ctx} {W : Nat → Prop}
    {h : Heap} {nx : Nat → Heap → Option Value} {o : Int}
    (hms : NoDef ms "Enumerator#with_index&")
    (hfit : ∀ j : Nat, j ≤ N → Fits c.mode (o + j))
    (hpack : PackMapsD W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h N nx)
    (Y : Blk) (st : St) (J : List Value → St → Prop) (hst : HeapUpd W h st.heap)
    (hJe : ∀ vs s (e : Env), J vs s → J vs { s with env := e })
    (hJh : ∀ vs s (t : Heap), J vs s → J vs { s with heap := s.heap ++ t })
    (hJ0 : J [] st)
    (hY : ∀ vs s, J vs s → HeapUpd W h s.heap → nx vs.length s.heap = none ∨
      (vs.length < N ∧ ∀ v, nx vs.length s.heap = some v →
        ∃ w s', Y [v, .int (o + vs.length)] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧
          J (vs ++ [w]) s')) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" a, .int o] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
        vs.length ≤ N ∧ nx vs.length s'.heap = none ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J vs s' := by
  obtain ⟨vs, s', hrun, hlen, hd, hu, hJn⟩ := wi_core_mapsD hfit hpack Y st
    [("%i", Value.int o), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a), ("%a", Value.int o)]
    (by simp [WiFrame, List.lookup, blockMarker]) J hst hJe hJh hJ0 hY
  exact ⟨vs, { s' with env := st.env }, enumr_with_index_unfold hms hrun, hlen, hd, rfl, hu, hJe _ _ _ hJn⟩

/-- **`xs.map.with_index(o) { |x, i| ... }`（ブロックが `xs` を書き換えてよい形）**: 番地 `b` の Enumerator が配列 `r` の `map` を
覚えていれば、ブロックつきの `with_index(o)` は、いまの配列 `r` の `vs.length` 番目と添字 `o + vs.length` をブロックに渡し、
その値を集める。いまの配列にその番目がなくなったところで終わる。ブロックは Enumerator `b` を書き換えないこと（Ruby のコードからは
書き換えられない）。値の数の上限 `N` が繰り返しの上限より小さく、添字が整数のモードに収まること。 -/
theorem arr_map_with_indexD {ms : Methods} {k b r N : Nat} {fsb : List (String × Value)} {c : Ctx}
    {W : Nat → Prop} {h : Heap} {o : Int}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#with_index&") (hWb : ¬ W b)
    (hfb : fieldsGet h b = some fsb) (hrecvb : Env.lookup fsb enumrRecv = .ref "Array" r)
    (hmethb : Env.lookup fsb enumrMeth = .sym "map") (hfuel : N < c.fuel)
    (hfit : ∀ j : Nat, j ≤ N → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : List Value → St → Prop) (hst : HeapUpd W h st.heap)
    (hJe : ∀ vs s (e : Env), J vs s → J vs { s with env := e })
    (hJh : ∀ vs s (t : Heap), J vs s → J vs { s with heap := s.heap ++ t })
    (hJ0 : J [] st)
    (hY : ∀ vs s, J vs s → HeapUpd W h s.heap → arrAt r vs.length s.heap = none ∨
      (vs.length < N ∧ ∀ v, arrAt r vs.length s.heap = some v →
        ∃ w s', Y [v, .int (o + vs.length)] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧
          J (vs ++ [w]) s')) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" b, .int o] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
        vs.length ≤ N ∧ arrAt r vs.length s'.heap = none ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J vs s' :=
  enumr_with_index_mapsD hms1 hfit (arr_map_packMapsD (k := k + 2) hms hWb hfb hrecvb hmethb hfuel) Y st J hst hJe hJh
    hJ0 hY

/-- **引数を省いたブロックつきの `with_index`（次の値を読み直す形）**: `enumr_with_index_mapsD` の、添字を 0 から数える形。
Spinel のモードでは `N` が `2^63 - 1` より小さいこと。 -/
theorem enumr_with_index0_mapsD {ms : Methods} {k a N : Nat} {c : Ctx} {W : Nat → Prop}
    {h : Heap} {nx : Nat → Heap → Option Value}
    (hms : NoDef ms "Enumerator#with_index&")
    (hmode : c.mode = .cruby ∨ N < 9223372036854775807)
    (hpack : PackMapsD W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h N nx)
    (Y : Blk) (st : St) (J : List Value → St → Prop) (hst : HeapUpd W h st.heap)
    (hJe : ∀ vs s (e : Env), J vs s → J vs { s with env := e })
    (hJh : ∀ vs s (t : Heap), J vs s → J vs { s with heap := s.heap ++ t })
    (hJ0 : J [] st)
    (hY : ∀ vs s, J vs s → HeapUpd W h s.heap → nx vs.length s.heap = none ∨
      (vs.length < N ∧ ∀ v, nx vs.length s.heap = some v →
        ∃ w s', Y [v, .int vs.length] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (vs ++ [w]) s')) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
        vs.length ≤ N ∧ nx vs.length s'.heap = none ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J vs s' := by
  have hfits := fits_of_n hmode
  obtain ⟨vs, s', hrun, hlen, hd, hu, hJn⟩ := wi_core_mapsD (o := 0) (fun j hj => by simpa using hfits j hj) hpack Y st
    [("%i", Value.int 0), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.ref "Enumerator" a)]
    (by simp [WiFrame, List.lookup, blockMarker]) J hst hJe hJh hJ0 (fun vs s hJ hh => by simpa using hY vs s hJ hh)
  exact ⟨vs, { s' with env := st.env }, enumr_with_index0_unfold hms hrun, hlen, hd, rfl, hu, hJe _ _ _ hJn⟩

/-- **`xs.map.with_index { |x, i| ... }`（引数を省いた `with_index`、ブロックが `xs` を書き換えてよい形）**: `arr_map_with_indexD` の
添字を 0 から数える形。 -/
theorem arr_map_with_index0D {ms : Methods} {k b r N : Nat} {fsb : List (String × Value)} {c : Ctx}
    {W : Nat → Prop} {h : Heap}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#with_index&") (hWb : ¬ W b)
    (hfb : fieldsGet h b = some fsb) (hrecvb : Env.lookup fsb enumrRecv = .ref "Array" r)
    (hmethb : Env.lookup fsb enumrMeth = .sym "map") (hfuel : N < c.fuel)
    (hmode : c.mode = .cruby ∨ N < 9223372036854775807)
    (Y : Blk) (st : St) (J : List Value → St → Prop) (hst : HeapUpd W h st.heap)
    (hJe : ∀ vs s (e : Env), J vs s → J vs { s with env := e })
    (hJh : ∀ vs s (t : Heap), J vs s → J vs { s with heap := s.heap ++ t })
    (hJ0 : J [] st)
    (hY : ∀ vs s, J vs s → HeapUpd W h s.heap → arrAt r vs.length s.heap = none ∨
      (vs.length < N ∧ ∀ v, arrAt r vs.length s.heap = some v →
        ∃ w s', Y [v, .int vs.length] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (vs ++ [w]) s')) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" b] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
        vs.length ≤ N ∧ arrAt r vs.length s'.heap = none ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J vs s' :=
  enumr_with_index0_mapsD hms1 hmode (arr_map_packMapsD (k := k + 2) hms hWb hfb hrecvb hmethb hfuel) Y st J hst hJe hJh
    hJ0 hY

end SpinelSem
