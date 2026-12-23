import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEnumrLookupSelect
import SpinelSem.EnumrOneCountLemmas
import SpinelSem.Specs.HashEwoTwo
import SpinelSem.Specs.HashEnumrLookupMap

/-!
# tests/programs/hash_enumr_lookup_select.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEnumrLookupSelect.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEnumrLookupSelect.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEnumrLookupSelect.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEnumrLookupSelect

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_enumr_lookup_select.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEnumrLookupSelect.program =
      { stdout := "[[1, 5], [3, 7]]\n[]\n2\n2\n2\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_enumr_lookup_select.rb のメソッド表。 -/
def hlsMs : Methods :=
  [HashEnumrLookupSelect.«each_select_lookup», HashEnumrLookupSelect.«slice_count_lookup»,
    HashEnumrLookupSelect.«ewo_count_lookup»]

theorem hlsMs_free : EnumrFree hlsMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hlsMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#select&", "Enumerator#count&", "Hash#each", "Hash#each_slice", "Hash#each_slice&",
      "Hash#each_with_object", "Hash#each_with_object&", "Enumerator#%each_pack&"]) :
    NoDef hlsMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

open HashEwoTwo (intPairs)

/-- キーが重ならない整数の組の列は、Hash の組の列にしてもキーが重ならない。 -/
theorem intPairs_nodup {ps : List (Int × Int)} (hnd : (ps.map Prod.fst).Nodup) : ((intPairs ps).map Prod.fst).Nodup := by
  have : (intPairs ps).map Prod.fst = (ps.map Prod.fst).map Value.int := by simp [intPairs, Function.comp_def]
  rw [this]
  exact List.Pairwise.map Value.int (fun a b h e => h (by injection e)) hnd

/-- キーが重ならないとき、`i` 番目の組のキーで引くとその組の値。 -/
theorem intPairs_lookup {ps : List (Int × Int)} (hnd : (ps.map Prod.fst).Nodup) (i : Nat) (hi : i < ps.length) :
    (intPairs ps).lookup (.int ps[i].1) = some (.int ps[i].2) := by
  have h := HashSliceConsLookupPush.lookup_nodup (intPairs_nodup hnd) i (by simpa [intPairs] using hi)
  simpa [intPairs] using h

/-- `assocR` の値の中身: `i` 番目の組 `[k, v]` の配列。 -/
theorem assocR_int {ps : List (Int × Int)} {L0 i : Nat} {H : Heap} {v : Value} (hR : assocR (intPairs ps) L0 i H v) :
    ∃ p, ∃ hi : i < ps.length, v = .ref "Array" p ∧ L0 ≤ p ∧ arrGet H p = some [.int ps[i].1, .int ps[i].2] := by
  obtain ⟨p, kv, hkv, rfl, hpL, hpg⟩ := hR
  have hi : i < ps.length := by
    have := (List.getElem?_eq_some_iff.1 hkv).1; simpa [intPairs] using this
  have : kv = (.int ps[i].1, .int ps[i].2) := by
    simp [intPairs, List.getElem?_map, List.getElem?_eq_getElem hi] at hkv; exact hkv.symm
  subst this
  exact ⟨p, hi, rfl, hpL, hpg⟩

/-!
### 組ごとに受け手の Hash をそのキーで引き、値が正の組を集める

`each_select_lookup(h)` は `h.each.select { |kv| h[kv[0]] > 0 }`。`select` は `enumr_select_stopsETX` に
`hash_enum_chunkStopsETXH` を重ねる（`B`・`X` は偽）。`select` はブロックに渡った組の配列 `[k, v]` の番地をそのまま集める。
-/

/-- **`each_select_lookup` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps`（キーは重ならない）で、動いている `each` がない
（数が 0）とき、`each_select_lookup(h)` は新しい配列を返す。その中身は番地の列 `qs` で、`qs` の中身は順に、値が正の組 `[k, v]`。
Hash は元のまま、出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem each_select_lookup_call (kk pa : Nat) (ps : List (Int × Int)) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hnd : (ps.map Prod.fst).Nodup) (hfuel : ps.length < c.fuel) :
    ∃ p qs st', table hlsMs (kk + 8) "each_select_lookup" [.ref "Hash" pa] c st = (.ok (.ref "Array" p), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (intPairs ps, d, 0) ∧
      arrGet st'.heap p = some (qs.map (.ref "Array")) ∧
      PairsAt st'.heap qs (intPairs (ps.filter (fun p => decide (p.2 > 0)))) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hb : ∃ p qs S2, denote (table hlsMs (kk + 7)) HashEnumrLookupSelect.«each_select_lookup».body c
        { st with env := ["h"].zip [Value.ref "Hash" pa] } = (.ok (.ref "Array" p), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (intPairs ps, d, 0) ∧ arrGet S2.heap p = some (qs.map (.ref "Array")) ∧
        PairsAt S2.heap qs (intPairs (ps.filter (fun p => decide (p.2 > 0)))) := by
    rw [HashEnumrLookupSelect.Code.«each_select_lookup_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa)]
    simp only [HashEnumrLookupSelect.Code.«each_select_lookup», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [Env.lookup, bindO_ok]
    obtain ⟨fs1, hen, hf1, hr1, hm1⟩ := hash_each_enumr (ms := hlsMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) hlsMs_free (hlsMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hen]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "select") = "Enumerator#select" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let L0 := H1.length + 1
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ qs : List Nat, vs = qs.map (.ref "Array") ∧ (∀ x ∈ qs, L0 ≤ x) ∧
        PairsAt s.heap qs (intPairs ((ps.take i).filter (fun p => decide (p.2 > 0))))
    let Q : Error → St → Prop := fun _ _ => False
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack := hash_enum_chunkStopsETXH (B := False) (X := False) (W := fun j => False ∨ j = H1.length) (k := kk + 4)
      (b := n0) (a := pa) (L0 := L0) (c := c) (h := H1 ++ [.arr []])
      (hlsMs_nodef _ (by simp)) (by simp [hH1, n0]) (by simp [hH1, n0]; omega) (fieldsGet_append_list hf1 _) hr1 hm1
      (hashGet_append_left (hashGet_append_left hh)) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_select_stopsETX (k := kk + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (f := "select") builtinEnumTarget_enumrSelect (hlsMs_nodef _ (by simp [blockName])) (by decide)
      (fun _ h => h.elim) (fun j hj => by subst hj; simp [H1]; omega) (fun s hs => by rw [hs]; simp [L0]) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J Q rfl
      (fun i vs s e h => h)
      (fun i vs s H ⟨h1, h2, qs, h3, h4, h5⟩ hu => ⟨h1, h2, qs, h3, h4,
        PairsAt.mono_mem (fun x hx ys hg => hu.arrGet (fun h => by
          have := h4 x hx; simp [L0, H1] at this; omega) hg) h5⟩)
      (fun _ _ _ h => h.elim)
      (fun i vs s o ⟨h1, h2, qs, h3, h4, h5⟩ => ⟨h1, h2, qs, h3, h4,
        PairsAt.mono_mem (fun q hq ys hg => by
          rw [arrGet_set_ne (by have := h4 q hq; simp [L0] at this; omega)]; exact hg) h5⟩)
      ⟨rfl, rfl, [], rfl, by simp, by simp [PairsAt, intPairs]⟩
      (by
        intro i hil vs s v ⟨ho, hfr, qs, hvs, hge, hpa1⟩ _ _ ⟨hR, m1, hg⟩
        obtain ⟨p, hi, rfl, hpL, hpg⟩ := assocR_int hR
        let Ex : Env := E0.set "kv" (.ref "Array" p)
        have hbind : bindParams E0 ["kv"] (yieldArgs ["kv"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["kv"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hlkv : Ex.lookup "kv" = .ref "Array" p := by simp [Ex, E0, Env.set, Env.lookup]
        have hlh' : Ex.lookup "h" = .ref "Hash" pa := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hlh', hlkv, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
        simp only [bindO_ok, dispatch_hash]
        rw [hash_get (st := ⟨Ex, s.out, s.heap, st.frames⟩) hg (by rfl), hashLookup_int, intPairs_lookup hnd i hi]
        simp only [Option.getD_some, bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
        · show restoreVars E0 ["kv"] Ex :: st.frames = E0 :: st.frames
          rw [hres]
        · rw [HashEwoTwo.filter_take_succ _ _ hi]
          by_cases hgt : ps[i].2 > 0
          · refine ⟨qs ++ [p], ?_, ?_, ?_⟩
            · simp [Value.truthy, hgt, hvs]
            · intro x hx
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact hge x hx
              · exact hpL
            · simp only [hgt, decide_true, ↓reduceIte, intPairs, List.map_append] at hpa1 ⊢
              exact hpa1.snoc (kv := (.int ps[i].1, .int ps[i].2)) hpg
          · refine ⟨qs, ?_, hge, ?_⟩
            · simp [Value.truthy, hgt, hvs]
            · simpa [hgt] using hpa1)
    rcases hcase with ⟨vs, rfl, -, -, hget, hu, ho, hfr, qs, hvs, -, hpa1⟩ | ⟨_, _, _, _, hQ, _⟩ | ⟨_, _, _, _, hQ, _⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) :=
        hashGet_upd hu (fun h => by simp [H1] at h; omega) (hashGet_append_left hh)
      refine ⟨_, qs, _, rfl, ho, hg1, by rw [hget, hvs], ?_⟩
      rwa [List.take_of_length_le (by simp [intPairs])] at hpa1
    · exact hQ.elim
    · exact hQ.elim
  obtain ⟨p, qs, S2, hb, ho, hg, hv, hpq⟩ := hb
  exact ⟨p, qs, _, table_call (m := HashEnumrLookupSelect.«each_select_lookup») rfl rfl hb, ho, hg, hv, hpq⟩

/-!
### 区切りごとに受け手の Hash を最初の組のキーで引き、値が正の区切りを数える

`slice_count_lookup(h, n)` は `h.each_slice(n).count { |s| h[s[0][0]] > 0 }`。`count` は `enumr_count_TX`（値を1つ渡す
Enumerator の `count`）に `hash_slice_enumr_chunkStopsETXH` を重ねる（`B`・`X` は偽）。
-/

/-- **前から `S` 個の区切り（`j` 番目の区切りは `j * K` 番目から）のうち、最初の組の値が正のものの数**。 -/
def slicePos (ps : List (Int × Int)) (K S : Nat) : Nat :=
  (List.range S).countP fun j => (ps[j * K]?.map fun p => decide (p.2 > 0)).getD false

theorem slicePos_succ (ps : List (Int × Int)) (K S : Nat) (hS : S * K < ps.length) :
    slicePos ps K (S + 1) = slicePos ps K S + if ps[S * K].2 > 0 then 1 else 0 := by
  by_cases h : ps[S * K].2 > 0 <;> simp [slicePos, List.range_succ, List.getElem?_eq_getElem hS, h]

/-- **`slice_count_lookup` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps`（キーは重ならない）で、動いている `each` がない
（数が 0）とき、`slice_count_lookup(h, n)`（`0 < n < 2^62`）は、最初の組の値が正の区切りの数を返す。Hash は元のまま、出力は変えない。
前提は、組の数が繰り返しの上限より小さいこと、区切りの数までの整数がモードに収まること。 -/
theorem slice_count_lookup_call (kk pa : Nat) (ps : List (Int × Int)) (d : Value) (n : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hnd : (ps.map Prod.fst).Nodup) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : ps.length < c.fuel) (hfit : ∀ j : Nat, j ≤ sliceLen ps.length n.toNat → Fits c.mode (j : Int)) :
    ∃ st', table hlsMs (kk + 8) "slice_count_lookup" [.ref "Hash" pa, .int n] c st =
      (.ok (.int (slicePos ps n.toNat (sliceLen ps.length n.toNat))), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (intPairs ps, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast] at hfit ⊢
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen ps.length K = S := ⟨_, rfl⟩
  have hSiff : ∀ j, j < S ↔ j * K < ps.length := fun j => by rw [← hSd]; exact lt_sliceLen_iff hK
  rw [hSd] at hfit ⊢
  have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hb : ∃ S2, denote (table hlsMs (kk + 7)) HashEnumrLookupSelect.«slice_count_lookup».body c
        { st with env := ["h", "n"].zip [Value.ref "Hash" pa, .int K] } = (.ok (.int (slicePos ps K S)), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (intPairs ps, d, 0) := by
    rw [HashEnumrLookupSelect.Code.«slice_count_lookup_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("n", Value.int K)]
    simp only [HashEnumrLookupSelect.Code.«slice_count_lookup», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [Env.lookup, bindO_ok]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := hash_each_slice_enumr (ms := hlsMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) (n := K) hlsMs_free (hlsMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ m = slicePos ps K i
    let Q : Error → St → Prop := fun _ _ => False
    have hpack := hash_slice_enumr_chunkStopsETXH (B := False) (X := False) (W := fun _ => False)
      (k := kk + 2) (b := n0) (a := pa) (c := c) (h := H1)
      (hlsMs_nodef _ (by simp)) (hlsMs_nodef _ (by simp)) id id (fun _ _ h => h)
      hf1 hr1 hm1 ha1 (hashGet_append_left hh) hK hK' (by simpa [hel] using hfuel)
    rw [hel, hSd] at hpack
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_TX (k := kk + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (hlsMs_nodef _ (by simp)) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) hpack hfit
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H h _ => h) (fun e s H h _ _ => h) ⟨rfl, rfl, by simp [slicePos]⟩
      (by
        intro i hil m s v ⟨ho, hfr, hm⟩ _ ⟨hR, m1, hg⟩
        have hjL : i * K < ps.length := (hSiff _).1 hil
        obtain ⟨q, qs, p, rfl, hqg, hidx, hjt, hpg⟩ := assocSliceR_at hR (t := 0) (Nat.lt_min.2 ⟨hK, by rw [hel]; omega⟩)
        change arrIndex qs 0 = _ at hidx
        simp only [Nat.add_zero] at hjt hpg
        simp only [intPairs, List.getElem_map] at hpg
        let Ex : Env := E0.set "s" (.ref "Array" q)
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["s"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlh' : Ex.lookup "h" = .ref "Hash" pa := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hlh', hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp only [bindO_ok, hidx, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
        simp only [bindO_ok, dispatch_hash]
        rw [hash_get (st := ⟨Ex, s.out, s.heap, st.frames⟩) hg (by rfl), hashLookup_int, intPairs_lookup hnd _ hjL]
        simp only [Option.getD_some, bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
        · show restoreVars E0 ["s"] Ex :: st.frames = E0 :: st.frames
          rw [hres]
        · rw [hm, slicePos_succ ps K i hjL]
          by_cases hx : ps[i * K].2 > 0 <;> simp [hx, Value.truthy])
    rcases hcase with ⟨m, rfl, -, hu, ho, hfr, hm⟩ | ⟨_, _, _, _, hQ, _⟩ | ⟨_, _, _, _, hQ, _⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) :=
        hashGet_upd hu id (hashGet_append_left hh)
      exact ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, by rw [hm], ho, hg1⟩
    · exact hQ.elim
    · exact hQ.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEnumrLookupSelect.«slice_count_lookup») rfl rfl hb, ho, hg⟩

/-!
### 組ごとに受け手の Hash をそのキーで引いて memo と比べ、大きい組を数える

`ewo_count_lookup(h, o)` は `h.each_with_object(o).count { |kv, m| h[kv[0]] > m }`。`count` は `enumr_count_twoTX` に
`hash_ewo_pack_stopsETXH` を重ねる（`B`・`X` は偽）。
-/

/-- **`ewo_count_lookup` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps`（キーは重ならない）で、動いている `each` がない
（数が 0）とき、`ewo_count_lookup(h, o)` は値が `o` より大きい組の数を返す。Hash は元のまま、出力は変えない。前提は、組の数が
繰り返しの上限より小さいこと、組の数までの整数がモードに収まること。 -/
theorem ewo_count_lookup_call (kk pa : Nat) (ps : List (Int × Int)) (d : Value) (o : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hnd : (ps.map Prod.fst).Nodup) (hfuel : ps.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ps.length → Fits c.mode (j : Int)) :
    ∃ st', table hlsMs (kk + 8) "ewo_count_lookup" [.ref "Hash" pa, .int o] c st =
      (.ok (.int (ps.countP (·.2 > o))), st') ∧ st'.out = st.out ∧ hashGet st'.heap pa = some (intPairs ps, d, 0) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hb : ∃ S2, denote (table hlsMs (kk + 7)) HashEnumrLookupSelect.«ewo_count_lookup».body c
        { st with env := ["h", "o"].zip [Value.ref "Hash" pa, .int o] } = (.ok (.int (ps.countP (·.2 > o))), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (intPairs ps, d, 0) := by
    rw [HashEnumrLookupSelect.Code.«ewo_count_lookup_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("o", Value.int o)]
    simp only [HashEnumrLookupSelect.Code.«ewo_count_lookup», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [Env.lookup, bindO_ok]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hlsMs) (k := kk + 5) (a := pa) (g := .int o) (c := c)
      (st := { st with env := E0 }) hlsMs_free (hlsMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      m = (ps.take i).countP (·.2 > o)
    let Q : Error → St → Prop := fun _ _ => False
    have hpack := hash_ewo_pack_stopsETXH (B := False) (X := False) (W := fun _ => False) (k := kk + 2) (b := n0)
      (a := pa) (L0 := H1.length) (c := c) (h := H1)
      (hlsMs_nodef _ (by simp)) (hlsMs_nodef _ (by simp)) id id hA.obj (hashGet_append_left hh)
      (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := kk + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (hlsMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨⟨p, _, _, _, hv, _, _, hg, _⟩, _⟩ => ⟨p, _, _, hv, hg⟩) (by simpa [hel] using hfit)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H h _ => h) (fun e s H h _ _ => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hm⟩ _ ⟨hR, m1, hg⟩ hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := HashEwoTwo.hashEwoR_get hR hp
        let Ex : Env := (E0.set "kv" (.ref "Array" q)).set "m" (.int o)
        have hbind : bindParams E0 ["kv", "m"] (yieldArgs ["kv", "m"] [Value.ref "Array" q, .int o] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hres : restoreVars E0 ["kv", "m"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hlkv : Ex.lookup "kv" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int o := by simp [Ex, E0, Env.set, Env.lookup]
        have hlh' : Ex.lookup "h" = .ref "Hash" pa := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hlh', hlkv, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_zero]
        simp only [bindO_ok, dispatch_hash]
        rw [hash_get (st := ⟨Ex, s.out, s.heap, st.frames⟩) hg (by rfl), hashLookup_int, intPairs_lookup hnd i hi]
        simp only [Option.getD_some, bindO_ok, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
        · show restoreVars E0 ["kv", "m"] Ex :: st.frames = E0 :: st.frames
          rw [hres]
        · rw [hm, List.take_add_one, List.getElem?_eq_getElem hi, List.countP_append]
          by_cases hx : ps[i].2 > o <;> simp [hx, Value.truthy])
    rcases hcase with ⟨m, rfl, -, hu, ho, hfr, hm⟩ | ⟨_, _, _, _, hQ, _⟩ | ⟨_, _, _, _, hQ, _⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) :=
        hashGet_upd hu id (hashGet_append_left hh)
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho, hg1⟩
      rw [hm, List.take_of_length_le (by simp [intPairs])]
    · exact hQ.elim
    · exact hQ.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEnumrLookupSelect.«ewo_count_lookup») rfl rfl hb, ho, hg⟩

end SpinelSem.Specs.HashEnumrLookupSelect
