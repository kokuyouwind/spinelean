import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEnumrLookupMap
import SpinelSem.Specs.HashSliceMapRestore
import SpinelSem.Specs.HashSliceConsLookupPush

/-!
# tests/programs/hash_enumr_lookup_map.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEnumrLookupMap.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEnumrLookupMap.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEnumrLookupMap.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEnumrLookupMap

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_enumr_lookup_map.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEnumrLookupMap.program =
      { stdout := "[5, -1, 7]\n[]\n[5, 7]\n[8, 0]\n[true, false, true]\n[]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_enumr_lookup_map.rb のメソッド表。 -/
def helMs : Methods :=
  [HashEnumrLookupMap.«each_map_lookup», HashEnumrLookupMap.«slice_map_lookup», HashEnumrLookupMap.«ewo_map_lookup»]

theorem helMs_free : EnumrFree helMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem helMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#map&", "Hash#each", "Hash#each_slice", "Hash#each_slice&", "Hash#each_with_object",
      "Hash#each_with_object&", "Enumerator#%each_pack&"]) :
    NoDef helMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem map_take_succ {α β : Type} (f : α → β) (l : List α) (i : Nat) (hi : i < l.length) :
    (l.take i).map f ++ [f l[i]] = (l.take (i + 1)).map f := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append]
  rfl

/-!
### 組ごとに、回している最中の受け手の Hash をそのキーで引く

`each_map_lookup(h)` は `h.each.map { |kv| h[kv[0]] }`。`map` は `enumr_map_stopsE_TX` に `hash_enum_chunkStopsETXH` を重ねる
（`B`・`X` は偽）。組の配列を渡すときに Hash の組と既定値が変わっていないこと（`HashHas`。動いている `each` の数だけは変わっている）を
受け取るので、`h[kv[0]]` は Hash の組の列から引ける。キーが重ならないので、引いた値はその組の値（`lookup_nodup`）。
-/

/-- **`each_map_lookup` の仕様**: 番地 `pa` の Hash の組の列が `es`（キーは整数 `kf j` で重ならない）で、動いている `each` がない
（数が 0）とき、`each_map_lookup(h)` は組の値を順に並べた新しい配列を返す。Hash は元のまま、出力は変えない。前提は、組の数が
繰り返しの上限より小さいこと。 -/
theorem each_map_lookup_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf : Nat → Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (es, d, 0)) (hk : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hnd : (es.map Prod.fst).Nodup) (hfuel : es.length < c.fuel) :
    ∃ p st', table helMs (kk + 8) "each_map_lookup" [.ref "Hash" pa] c st = (.ok (.ref "Array" p), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) ∧ arrGet st'.heap p = some (es.map Prod.snd) := by
  have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hb : ∃ p S2, denote (table helMs (kk + 7)) HashEnumrLookupMap.«each_map_lookup».body c
        { st with env := ["h"].zip [Value.ref "Hash" pa] } = (.ok (.ref "Array" p), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (es, d, 0) ∧ arrGet S2.heap p = some (es.map Prod.snd) := by
    rw [HashEnumrLookupMap.Code.«each_map_lookup_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa)]
    simp only [HashEnumrLookupMap.Code.«each_map_lookup», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    have hlh : List.lookup "h" E0 = some (.ref "Hash" pa) := rfl
    simp only [Env.lookup, bindO_ok]
    obtain ⟨fs1, hen, hf1, hr1, hm1⟩ := hash_each_enumr (ms := helMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) helMs_free (helMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hen]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      vs = (es.take i).map Prod.snd
    let Q : Error → St → Prop := fun _ _ => False
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack := hash_enum_chunkStopsETXH (B := False) (X := False) (W := fun j => False ∨ j = H1.length) (k := kk + 4)
      (b := n0) (a := pa) (L0 := H1.length + 1) (c := c) (h := H1 ++ [.arr []])
      (helMs_nodef _ (by simp)) (by simp [hH1, n0]) (by simp [hH1, n0]; omega) (fieldsGet_append_list hf1 _) hr1 hm1
      (hashGet_append_left (hashGet_append_left hh)) hfuel
    obtain ⟨r, s', hrun, hcase⟩ := enumr_map_stopsE_TX (k := kk + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (helMs_nodef _ (by simp)) (ValsOther.of_meth hf1 hm1) (fun _ h => h.elim)
      (fun j hj => by subst hj; simp [H1]; omega) (fun s hs => by rw [hs]; simp) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J Q rfl
      (fun i vs s e h => h) (fun i vs s H h _ => h) (fun e s H h _ _ => h) (fun i vs s o h => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil vs s v ⟨ho, hfr, hvs⟩ _ _ ⟨⟨p, kv, hkv, hv, _, hpg⟩, m1, hg⟩
        subst hv
        have hi : i < es.length := (List.getElem?_eq_some_iff.1 hkv).1
        obtain rfl : es[i] = kv := (List.getElem?_eq_some_iff.1 hkv).2
        let Ex : Env := E0.set "kv" (.ref "Array" p)
        have hbind : bindParams E0 ["kv"] (yieldArgs ["kv"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["kv"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hlkv : Ex.lookup "kv" = .ref "Array" p := by simp [Ex, E0, Env.set, Env.lookup]
        have hlh' : Ex.lookup "h" = .ref "Hash" pa := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hlh', hlkv, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
        simp only [bindO_ok, dispatch_hash]
        rw [hk i hi, hash_get (st := ⟨Ex, s.out, s.heap, st.frames⟩) hg (by rfl), hashLookup_int, ← hk i hi,
          HashSliceConsLookupPush.lookup_nodup hnd i hi]
        simp only [Option.getD_some, retToO, handleO, excO]
        refine .inl ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
        · show restoreVars E0 ["kv"] Ex :: st.frames = E0 :: st.frames
          rw [hres]
        · rw [hvs]
          exact map_take_succ Prod.snd es i hi)
    rcases hcase with ⟨vs, rfl, -, -, hget, hu, ho, hfr, hvs⟩ | ⟨_, _, _, _, hQ, _⟩ | ⟨_, _, _, _, hQ, _⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (es, d, 0) :=
        hashGet_upd hu (fun h => by simp [H1] at h; omega) (hashGet_append_left hh)
      refine ⟨_, _, rfl, ho, hg1, ?_⟩
      rw [hget, hvs, List.take_of_length_le (by simp)]
    · exact hQ.elim
    · exact hQ.elim
  obtain ⟨p, S2, hb, ho, hg, hv⟩ := hb
  exact ⟨p, _, table_call (m := HashEnumrLookupMap.«each_map_lookup») rfl rfl hb, ho, hg, hv⟩

/-!
### 区切りごとに、回している最中の受け手の Hash を最初の組のキーで引く

`slice_map_lookup(h, n)` は `h.each_slice(n).map { |s| h[s[0][0]] }`。`map` は `enumr_map_stopsE_TX` に
`hash_slice_enumr_chunkStopsETXH` を重ねる（`B`・`X` は偽）。
-/

/-- **`S` 個の区切り（`j` 番目の区切りは `j * K` 番目から）の最初の組の値**。 -/
def sliceHeadVals (es : List (Value × Value)) (K S : Nat) : List Value :=
  (List.range S).map fun j => (es[j * K]?.map Prod.snd).getD .nil

theorem sliceHeadVals_succ (es : List (Value × Value)) (K S : Nat) (hS : S * K < es.length) :
    sliceHeadVals es K (S + 1) = sliceHeadVals es K S ++ [es[S * K].2] := by
  simp [sliceHeadVals, List.range_succ, List.getElem?_eq_getElem hS]

/-- **`slice_map_lookup` の仕様**: 番地 `pa` の Hash の組の列が `es`（キーは整数 `kf j` で重ならない）で、動いている `each` がない
（数が 0）とき、`slice_map_lookup(h, n)`（`0 < n < 2^62`）は、区切りごとの最初の組の値を順に並べた新しい配列を返す。Hash は元のまま、
出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem slice_map_lookup_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf : Nat → Int) (n : Int) (c : Ctx)
    (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hk : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hnd : (es.map Prod.fst).Nodup) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ p st', table helMs (kk + 8) "slice_map_lookup" [.ref "Hash" pa, .int n] c st = (.ok (.ref "Array" p), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) ∧
      arrGet st'.heap p = some (sliceHeadVals es n.toNat (sliceLen es.length n.toNat)) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen es.length K = S := ⟨_, rfl⟩
  have hSiff : ∀ j, j < S ↔ j * K < es.length := fun j => by rw [← hSd]; exact lt_sliceLen_iff hK
  rw [hSd]
  have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hb : ∃ p S2, denote (table helMs (kk + 7)) HashEnumrLookupMap.«slice_map_lookup».body c
        { st with env := ["h", "n"].zip [Value.ref "Hash" pa, .int K] } = (.ok (.ref "Array" p), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (es, d, 0) ∧ arrGet S2.heap p = some (sliceHeadVals es K S) := by
    rw [HashEnumrLookupMap.Code.«slice_map_lookup_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("n", Value.int K)]
    simp only [HashEnumrLookupMap.Code.«slice_map_lookup», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [Env.lookup, bindO_ok]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := hash_each_slice_enumr (ms := helMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) (n := K) helMs_free (helMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      vs = sliceHeadVals es K i
    let Q : Error → St → Prop := fun _ _ => False
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack := hash_slice_enumr_chunkStopsETXH (B := False) (X := False) (W := fun j => False ∨ j = H1.length)
      (k := kk + 2) (b := n0) (a := pa) (c := c) (h := H1 ++ [.arr []])
      (helMs_nodef _ (by simp)) (helMs_nodef _ (by simp)) (by simp [hH1, n0]) (by simp [hH1, n0]; omega)
      (fun j hj => by simp at hj ⊢; omega) (fieldsGet_append_list hf1 _) hr1 hm1 ha1
      (hashGet_append_left (hashGet_append_left hh)) hK hK' hfuel
    rw [hSd] at hpack
    obtain ⟨r, s', hrun, hcase⟩ := enumr_map_stopsE_TX (k := kk + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (helMs_nodef _ (by simp)) (ValsOther.of_meth hf1 hm1) (fun _ h => h.elim)
      (fun j hj => by subst hj; simp [H1]; omega) (fun s _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J Q rfl
      (fun i vs s e h => h) (fun i vs s H h _ => h) (fun e s H h _ _ => h) (fun i vs s o h => h)
      ⟨rfl, rfl, by simp [sliceHeadVals]⟩
      (by
        intro i hil vs s v ⟨ho, hfr, hvs⟩ _ _ ⟨hR, m1, hg⟩
        have hjL : i * K < es.length := (hSiff _).1 hil
        obtain ⟨q, ps, p, rfl, hqg, hidx, hjt, hpg⟩ := assocSliceR_at hR (t := 0) (Nat.lt_min.2 ⟨hK, by omega⟩)
        change arrIndex ps 0 = _ at hidx
        simp only [Nat.add_zero] at hjt hpg
        let Ex : Env := E0.set "s" (.ref "Array" q)
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["s"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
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
        rw [hk _ hjt, hash_get (st := ⟨Ex, s.out, s.heap, st.frames⟩) hg (by rfl), hashLookup_int, ← hk _ hjt,
          HashSliceConsLookupPush.lookup_nodup hnd _ hjt]
        simp only [Option.getD_some, retToO, handleO, excO]
        refine .inl ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
        · show restoreVars E0 ["s"] Ex :: st.frames = E0 :: st.frames
          rw [hres]
        · rw [hvs, sliceHeadVals_succ es K i hjL])
    rcases hcase with ⟨vs, rfl, -, -, hget, hu, ho, hfr, hvs⟩ | ⟨_, _, _, _, hQ, _⟩ | ⟨_, _, _, _, hQ, _⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (es, d, 0) :=
        hashGet_upd hu (fun h => by simp [H1] at h; omega) (hashGet_append_left hh)
      exact ⟨_, _, rfl, ho, hg1, by rw [hget, hvs]⟩
    · exact hQ.elim
    · exact hQ.elim
  obtain ⟨p, S2, hb, ho, hg, hv⟩ := hb
  exact ⟨p, _, table_call (m := HashEnumrLookupMap.«slice_map_lookup») rfl rfl hb, ho, hg, hv⟩

/-!
### 組ごとに、回している最中の受け手の Hash をそのキーで引いて memo と比べる

`ewo_map_lookup(h, o)` は `h.each_with_object(o).map { |kv, m| h[kv[0]] > m }`。`map` は `enumr_map_stopsE_twoTX` に
`hash_ewo_pack_stopsETXH` を重ねる（`B`・`X` は偽）。
-/

/-- **前から `i` 個の組で、値 `vf j` が `o` より大きいか**。 -/
def gtVals (vf : Nat → Int) (o : Int) (i : Nat) : List Value :=
  (List.range i).map fun j => .bool (decide (vf j > o))

theorem gtVals_succ (vf : Nat → Int) (o : Int) (i : Nat) :
    gtVals vf o (i + 1) = gtVals vf o i ++ [.bool (decide (vf i > o))] := by
  simp [gtVals, List.range_succ]

/-- **`ewo_map_lookup` の仕様**: 番地 `pa` の Hash の組の列が `es`（キーは整数 `kf j` で重ならず、値は整数 `vf j`）で、動いている
`each` がない（数が 0）とき、`ewo_map_lookup(h, o)` は、組ごとに値が `o` より大きいかを順に並べた新しい配列を返す。Hash は元のまま、
出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem ewo_map_lookup_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf vf : Nat → Int) (o : Int) (c : Ctx)
    (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hk : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hnd : (es.map Prod.fst).Nodup) (hfuel : es.length < c.fuel) :
    ∃ p st', table helMs (kk + 8) "ewo_map_lookup" [.ref "Hash" pa, .int o] c st = (.ok (.ref "Array" p), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) ∧ arrGet st'.heap p = some (gtVals vf o es.length) := by
  have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hb : ∃ p S2, denote (table helMs (kk + 7)) HashEnumrLookupMap.«ewo_map_lookup».body c
        { st with env := ["h", "o"].zip [Value.ref "Hash" pa, .int o] } = (.ok (.ref "Array" p), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (es, d, 0) ∧ arrGet S2.heap p = some (gtVals vf o es.length) := by
    rw [HashEnumrLookupMap.Code.«ewo_map_lookup_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("o", Value.int o)]
    simp only [HashEnumrLookupMap.Code.«ewo_map_lookup», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [Env.lookup, bindO_ok]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := helMs) (k := kk + 5) (a := pa) (g := .int o) (c := c)
      (st := { st with env := E0 }) helMs_free (helMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      vs = gtVals vf o i
    let Q : Error → St → Prop := fun _ _ => False
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack := hash_ewo_pack_stopsETXH (B := False) (X := False) (W := fun j => False ∨ j = H1.length) (k := kk + 2)
      (b := n0) (a := pa) (L0 := H1.length + 1) (c := c) (h := H1 ++ [.arr []])
      (helMs_nodef _ (by simp)) (helMs_nodef _ (by simp)) (by simp [hH1]) (by simp [hH1]; omega)
      (hA.obj.append _) (hashGet_append_left (hashGet_append_left hh)) hfuel
    obtain ⟨r, s', hrun, hcase⟩ := enumr_map_stopsE_twoTX (k := kk + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (helMs_nodef _ (by simp)) hA.obj.valsTwo (fun _ h => h.elim)
      (fun j hj => by subst hj; simp [H1]; omega) (fun s hs => by rw [hs]; simp) hpack
      (fun _ _ _ ⟨⟨p, _, _, _, hv, _, _, hg, _⟩, _⟩ => ⟨p, _, _, hv, hg⟩)
      Y (by subst hY; intro s p x0 x1 hp; exact yieldBlkO_split (by decide) hp)
      { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J Q rfl
      (fun i vs s e h => h) (fun i vs s H h _ => h) (fun e s H h _ _ => h) (fun i vs s o h => h) ⟨rfl, rfl, by simp [gtVals]⟩
      (by
        intro i hil vs s v ⟨ho, hfr, hvs⟩ _ _ ⟨⟨p, q, kv, hkv, hv', _, _, hp, hq⟩, m1, hg⟩
        subst hv'
        have hi : i < es.length := (List.getElem?_eq_some_iff.1 hkv).1
        obtain rfl : es[i] = kv := (List.getElem?_eq_some_iff.1 hkv).2
        let Ex : Env := (E0.set "kv" (.ref "Array" q)).set "m" (.int o)
        have hbind : bindParams E0 ["kv", "m"] (yieldArgs ["kv", "m"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hp, bindParams, Ex]
        have hres : restoreVars E0 ["kv", "m"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hlkv : Ex.lookup "kv" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int o := by simp [Ex, E0, Env.set, Env.lookup]
        have hlh' : Ex.lookup "h" = .ref "Hash" pa := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hlh', hlkv, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_zero]
        simp only [bindO_ok, dispatch_hash]
        rw [hk i hi, hash_get (st := ⟨Ex, s.out, s.heap, st.frames⟩) hg (by rfl), hashLookup_int, ← hk i hi,
          HashSliceConsLookupPush.lookup_nodup hnd i hi, hv i hi]
        simp only [Option.getD_some, bindO_ok, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
        refine .inl ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
        · show restoreVars E0 ["kv", "m"] Ex :: st.frames = E0 :: st.frames
          rw [hres]
        · rw [hvs, gtVals_succ])
    rcases hcase with ⟨vs, rfl, -, -, hget, hu, ho, hfr, hvs⟩ | ⟨_, _, _, _, hQ, _⟩ | ⟨_, _, _, _, hQ, _⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (es, d, 0) :=
        hashGet_upd hu (fun h => by simp [H1] at h; omega) (hashGet_append_left hh)
      exact ⟨_, _, rfl, ho, hg1, by rw [hget, hvs]⟩
    · exact hQ.elim
    · exact hQ.elim
  obtain ⟨p, S2, hb, ho, hg, hv⟩ := hb
  exact ⟨p, _, table_call (m := HashEnumrLookupMap.«ewo_map_lookup») rfl rfl hb, ho, hg, hv⟩

end SpinelSem.Specs.HashEnumrLookupMap
