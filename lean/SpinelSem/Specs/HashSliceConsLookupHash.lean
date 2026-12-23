import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceConsLookupHash
import SpinelSem.Specs.HashSliceConsSetHash
import SpinelSem.Specs.HashSliceConsLookupPush

/-!
# tests/programs/hash_slice_cons_lookup_hash.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceConsLookupHash.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceConsLookupHash.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceConsLookupHash.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceConsLookupHash

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_cons_lookup_hash.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceConsLookupHash.program =
      { stdout := "{1 => -4, 3 => -8, 9 => 1}\n{1 => 4}\n{}\n{10 => 3, 40 => 4}\n{5 => 2, 3 => -4, 7 => 6, 9 => -8}\n{}\n{}\n{10 => 1, 20 => -300, 30 => 3, 40 => 4}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_slice_cons_lookup_hash.rb のメソッド表。 -/
def lhMs : Methods := [HashSliceConsLookupHash.«hash_slice_lookup_hash», HashSliceConsLookupHash.«hash_cons_lookup_hash»]

theorem lhMs_nodef (f : String) (hf : f ∈ ["Hash#each_slice&", "Hash#each_cons&"]) : NoDef lhMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Hash の区切り・窓ごとに、受け手の Hash を引いた値を別の Hash に `g[キー] = 値` と書く

どちらのメソッドも、空の Hash `g` を作り、区切り・窓 `w` ごとに `g[…] = h[…]` と書く。外は `hash_each_slice_stopsETH`・
`hash_each_cons_stopsETH` で、ブロックが書き換えてよい番地は `g` の Hash だけ。区切り・窓を渡すときに受け手の Hash の組と既定値が
変わっていないこと（`HashHas`）を受け取るので、ブロックは回している最中の `h` を読める。キーが重ならないので、`h[キー]` は
その組の値になる（`HashSliceConsLookupPush.assocR_kv`）。`g` の組は、区切り・窓ごとの `hashInsert` を前から順に重ねたもの。
-/

/-- **`S` 個の区切り（`j` 番目の区切りは `j * K` 番目から `min K (L - j * K)` 個）について、区切りの最初の組のキー
`kf (j * K)` から区切りの最後の組の値 `vf (j * K + min K (L - j * K) - 1)` への対応を、前の区切りから順に `hashInsert` で
書いた組の列**。 -/
def sliceFirstLast (kf vf : Nat → Int) (L K S : Nat) : List (Value × Value) :=
  (List.range S).foldl (fun es j => hashInsert es (.int (kf (j * K))) (.int (vf (j * K + min K (L - j * K) - 1)))) []

/-- **`S` 個の窓（`j` 番目の窓は `j` 番目から `K` 個）について、窓の最後の組のキー `kf (j + K - 1)` から最初の組の値 `vf j`
への対応を、前の窓から順に `hashInsert` で書いた組の列**。 -/
def consLastFirst (kf vf : Nat → Int) (K S : Nat) : List (Value × Value) :=
  (List.range S).foldl (fun es j => hashInsert es (.int (kf (j + K - 1))) (.int (vf j))) []

theorem sliceFirstLast_succ (kf vf : Nat → Int) (L K S : Nat) :
    sliceFirstLast kf vf L K (S + 1) =
      hashInsert (sliceFirstLast kf vf L K S) (.int (kf (S * K))) (.int (vf (S * K + min K (L - S * K) - 1))) := by
  simp [sliceFirstLast, List.range_succ, List.foldl_append]

theorem consLastFirst_succ (kf vf : Nat → Int) (K S : Nat) :
    consLastFirst kf vf K (S + 1) = hashInsert (consLastFirst kf vf K S) (.int (kf (S + K - 1))) (.int (vf S)) := by
  simp [consLastFirst, List.range_succ, List.foldl_append]

/-- 空でない配列の `-1` 番目は最後の要素。 -/
theorem arrIndex_neg_one (ps : List Value) (h : 0 < ps.length) : arrIndex ps (-1) = ps[ps.length - 1] := by
  simp -implicitDefEqProofs only [arrIndex, normIndex]
  have : (-1 : Int) + (ps.length : Int) = ((ps.length - 1 : Nat) : Int) := by omega
  simp -implicitDefEqProofs only [show (-1 : Int) < 0 by decide, ↓reduceIte, this]
  simp [show ps.length - 1 < ps.length by omega, List.getD_eq_getElem?_getD]

/-- 受け手の Hash を整数のキーで引く: 組の列 `es` に `kf j ↦ vf j` があれば、`h[kf j]` は `vf j`。 -/
theorem hash_lookup_run {call : Callee} {c : Ctx} {st : St} {ha : Nat} {es : List (Value × Value)} {d : Value} {m0 : Nat}
    {x y : Int} (hg : hashGet st.heap ha = some (es, d, m0)) (hl : es.lookup (.int x) = some (.int y)) :
    dispatch call (.ref "Hash" ha) "[]" [.int x] c st = (.ok (.int y), st) := by
  rw [dispatch_hash, hash_get hg (by rfl), hashLookup_int, hl]
  rfl

/-- **`hash_slice_lookup_hash` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）のキーが整数 `kf j`、値が整数 `vf j` で、
キーが重ならないとき、`hash_slice_lookup_hash(h, k)` は新しい Hash を返し、その組は、組を `k` 個ずつに区切った `sliceLen L k` 個の
区切りのそれぞれで、最初の組のキーから、区切りの最後の組のキーで受け手の Hash を引いた値（その組の値）への対応を前から順に
書いたもの（`sliceFirstLast`）、既定値は nil。出力は変えない。前提は、キーが重ならないこと（`hnd`）、`0 < k < 2^62`（`each_slice` の
引数の範囲）と、`L` が繰り返しの上限より小さいこと。 -/
theorem hash_slice_lookup_hash_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k : Int) (c : Ctx)
    (st : St) (kf vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j)) (hnd : (es.map Prod.fst).Nodup)
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ g st', table lhMs (kk + 8) "hash_slice_lookup_hash" [.ref "Hash" ha, .int k] c st =
      (.ok (.ref "Hash" g), st') ∧
      hashGet st'.heap g = some (sliceFirstLast kf vf es.length k.toNat (sliceLen es.length k.toNat), .nil, 0) ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel ⊢
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen L K = S := ⟨_, rfl⟩
  rw [hSd]
  have hal : ha < st.heap.length := HashSliceConsSetHash.hashGet_lt' hh
  have hb : ∃ ga S2, denote (table lhMs (kk + 7)) HashSliceConsLookupHash.«hash_slice_lookup_hash».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.ref "Hash" ga), S2) ∧ hashGet S2.heap ga = some (sliceFirstLast kf vf L K S, .nil, 0) ∧ S2.out = st.out := by
    rw [HashSliceConsLookupHash.Code.«hash_slice_lookup_hash_eq»]
    simp -implicitDefEqProofs only [HashSliceConsLookupHash.Code.«hash_slice_lookup_hash», RubyM.bind_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    let ga := st.heap.length
    let H4 : Heap := st.heap ++ [.hash [] .nil 0]
    let E0 : Env := [("g", Value.ref "Hash" ga), ("h", Value.ref "Hash" ha), ("k", Value.int K)]
    have hE0 : Env.set [("h", Value.ref "Hash" ha), ("k", Value.int K)] "g" (.ref "Hash" ga) = E0 := by
      simp [E0, Env.set]
    rw [hashLit_run]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    erw [hE0]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [var_run, hlh, hlk, bindO_ok]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_slice") = "Hash#each_slice" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    have hga0 : hashGet H4 ga = some (sliceFirstLast kf vf L K 0, .nil, 0) := by simp [H4, ga, hashGet, sliceFirstLast]
    let J : Nat → St → Prop := fun i s =>
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧ hashGet s.heap ga = some (sliceFirstLast kf vf L K i, .nil, 0)
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_slice_stopsETH (W := (· = ga)) (k := kk + 4) (a := ha) (h := H4)
      (lhMs_nodef _ (by simp)) hK hK' (by rw [hL]; exact hfuel) (by simp -implicitDefEqProofs only [ga]; omega)
      (fun j hj => by simp -implicitDefEqProofs only [H4, ga, List.length_append, List.length_singleton] at hj ⊢; omega)
      (hashGet_append_left hh)
      Y { env := E0, out := st.out, heap := H4, frames := E0 :: st.frames } J (fun _ _ => False) trivial
      (HeapUpd.refl _ _) (fun i s e h => h)
      (fun i s t h hT => ⟨h.1, h.2.1, HashSliceConsSetHash.HeapUpd.hashGet' hT (by simp -implicitDefEqProofs only [ga]; omega) h.2.2⟩)
      (fun _ _ _ h _ _ => h) ⟨rfl, rfl, hga0⟩
      (by
        intro i hil s v ⟨ho, hfr, hgs⟩ _ ⟨hR, m0, hhs⟩
        rw [hL, hSd] at hil
        obtain ⟨q, ps, rfl, hqL, hqg, hpl, hp⟩ := hR
        rw [hL] at hpl
        have hps0 : 0 < ps.length := by rw [hpl]; exact HashSliceConsSetHash.slice_pos hK (by rw [hSd]; exact hil)
        obtain ⟨⟨p0, hp0, -, hp0g⟩, -⟩ := HashSliceConsLookupPush.assocR_kv (ra := ga) hkey hv hnd (by simp [H4, ga]) (hp 0 hps0)
        obtain ⟨⟨p1, hp1, -, hp1g⟩, hlk1⟩ :=
          HashSliceConsLookupPush.assocR_kv (ra := ga) hkey hv hnd (by simp [H4, ga]) (hp (ps.length - 1) (by omega))
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E0.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        simp -implicitDefEqProofs only [hbind]
        have hlw : (E0.set "w" (.ref "Array" q)).lookup "w" = .ref "Array" q := Env.lookup_set_self _ _ _
        have hlg : (E0.set "w" (.ref "Array" q)).lookup "g" = .ref "Hash" ga := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E0, Env.lookup, List.lookup]
        have hlh' : (E0.set "w" (.ref "Array" q)).lookup "h" = .ref "Hash" ha := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hlh
        have hneg : Fits c.mode (-1) := fits_of_le (by decide) (by decide)
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hlw, hlg, bindO_ok, lit_run (fits_zero' c.mode), lit_run hneg,
          dispatch_array]
        have h0 : arrIndex ps 0 = ps[0] := arrIndex_of_lt ps hps0
        rw [arr_index_run (by rfl) hqg, h0, hp0]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hp0g, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [hlw]
        simp -implicitDefEqProofs only [dispatch_array]
        rw [arr_index_run (by rfl) hqg, arrIndex_neg_one ps hps0, hp1]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hp1g, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [hlh', hash_lookup_run (st := ⟨E0.set "w" (.ref "Array" q), s.out, s.heap, st.frames⟩) hhs hlk1]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_hash]
        rw [hash_set (st := ⟨E0.set "w" (.ref "Array" q), s.out, s.heap, st.frames⟩) hgs rfl]
        simp -implicitDefEqProofs only [retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ga)) rfl _, ho, ?_, ?_⟩
        · show restoreVars E0 ["w"] (E0.set "w" (.ref "Array" q)) :: st.frames = E0 :: st.frames
          rw [restore_set_of_none (by simp [E0, List.lookup])]
        · simp -implicitDefEqProofs only [St.setHeap]
          rw [HashSliceConsSetHash.hashGet_set_self' (HashSliceConsSetHash.hashGet_lt' hgs), sliceFirstLast_succ, ← hpl, Nat.add_zero, Nat.add_sub_assoc hps0])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, -, ho, hfr, hgs⟩ | ⟨e, rfl, hf⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H4, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨ga, { s' with env := E0, frames := st.frames }, ?_, hgs, ho⟩
      simp [bindO, E0, Env.lookup, List.lookup]
    · exact hf.elim
  obtain ⟨ga, S2, hb, hga, ho⟩ := hb
  exact ⟨ga, _, table_call (m := HashSliceConsLookupHash.«hash_slice_lookup_hash») rfl rfl hb, hga, ho⟩

/-- **`hash_cons_lookup_hash` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）のキーが整数 `kf j`、値が整数 `vf j` で、
キーが重ならないとき、`hash_cons_lookup_hash(h, k)` は新しい Hash を返し、その組は、`L + 1 - k` 個の窓（`j` 番目から `k` 個の組）の
それぞれで、最後の組のキーから、窓の最初の組のキーで受け手の Hash を引いた値（その組の値）への対応を前から順に書いたもの
（`consLastFirst`）、既定値は nil。出力は変えない。前提は、キーが重ならないこと（`hnd`）、`0 < k < 2^62`（`each_cons` の引数の範囲）と、
`L` が繰り返しの上限より小さいこと。 -/
theorem hash_cons_lookup_hash_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k : Int) (c : Ctx)
    (st : St) (kf vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j)) (hnd : (es.map Prod.fst).Nodup)
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ g st', table lhMs (kk + 8) "hash_cons_lookup_hash" [.ref "Hash" ha, .int k] c st =
      (.ok (.ref "Hash" g), st') ∧
      hashGet st'.heap g = some (consLastFirst kf vf k.toNat (es.length + 1 - k.toNat), .nil, 0) ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel ⊢
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  rw [hSd]
  have hal : ha < st.heap.length := HashSliceConsSetHash.hashGet_lt' hh
  have hb : ∃ ga S2, denote (table lhMs (kk + 7)) HashSliceConsLookupHash.«hash_cons_lookup_hash».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.ref "Hash" ga), S2) ∧ hashGet S2.heap ga = some (consLastFirst kf vf K S, .nil, 0) ∧ S2.out = st.out := by
    rw [HashSliceConsLookupHash.Code.«hash_cons_lookup_hash_eq»]
    simp -implicitDefEqProofs only [HashSliceConsLookupHash.Code.«hash_cons_lookup_hash», RubyM.bind_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    let ga := st.heap.length
    let H4 : Heap := st.heap ++ [.hash [] .nil 0]
    let E0 : Env := [("g", Value.ref "Hash" ga), ("h", Value.ref "Hash" ha), ("k", Value.int K)]
    have hE0 : Env.set [("h", Value.ref "Hash" ha), ("k", Value.int K)] "g" (.ref "Hash" ga) = E0 := by
      simp [E0, Env.set]
    rw [hashLit_run]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    erw [hE0]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [var_run, hlh, hlk, bindO_ok]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_cons") = "Hash#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    have hga0 : hashGet H4 ga = some (consLastFirst kf vf K 0, .nil, 0) := by simp [H4, ga, hashGet, consLastFirst]
    let J : Nat → St → Prop := fun i s =>
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧ hashGet s.heap ga = some (consLastFirst kf vf K i, .nil, 0)
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_cons_stopsETH (W := (· = ga)) (k := kk + 4) (a := ha) (h := H4)
      (lhMs_nodef _ (by simp)) hK hK' (by rw [hL]; exact hfuel) (by simp -implicitDefEqProofs only [ga]; omega)
      (fun j hj => by simp -implicitDefEqProofs only [H4, ga, List.length_append, List.length_singleton] at hj ⊢; omega)
      (hashGet_append_left hh)
      Y { env := E0, out := st.out, heap := H4, frames := E0 :: st.frames } J (fun _ _ => False) trivial
      (HeapUpd.refl _ _) (fun i s e h => h)
      (fun i s t h hT => ⟨h.1, h.2.1, HashSliceConsSetHash.HeapUpd.hashGet' hT (by simp -implicitDefEqProofs only [ga]; omega) h.2.2⟩)
      (fun _ _ _ h _ _ => h) ⟨rfl, rfl, hga0⟩
      (by
        intro i hil s v ⟨ho, hfr, hgs⟩ _ ⟨hR, m0, hhs⟩
        rw [hL, hSd] at hil
        obtain ⟨q, ps, rfl, hqL, hqg, hpl, hp⟩ := hR
        have hps0 : 0 < ps.length := by rw [hpl]; exact hK
        obtain ⟨⟨p0, hp0, -, hp0g⟩, hlk0⟩ := HashSliceConsLookupPush.assocR_kv (ra := ga) hkey hv hnd (by simp [H4, ga]) (hp 0 hps0)
        obtain ⟨⟨p1, hp1, -, hp1g⟩, -⟩ :=
          HashSliceConsLookupPush.assocR_kv (ra := ga) hkey hv hnd (by simp [H4, ga]) (hp (ps.length - 1) (by omega))
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E0.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        simp -implicitDefEqProofs only [hbind]
        have hlw : (E0.set "w" (.ref "Array" q)).lookup "w" = .ref "Array" q := Env.lookup_set_self _ _ _
        have hlg : (E0.set "w" (.ref "Array" q)).lookup "g" = .ref "Hash" ga := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E0, Env.lookup, List.lookup]
        have hlh' : (E0.set "w" (.ref "Array" q)).lookup "h" = .ref "Hash" ha := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hlh
        have hneg : Fits c.mode (-1) := fits_of_le (by decide) (by decide)
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hlw, hlg, bindO_ok, lit_run (fits_zero' c.mode), lit_run hneg,
          dispatch_array]
        rw [arr_index_run (by rfl) hqg, arrIndex_neg_one ps hps0, hp1]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hp1g, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [hlw]
        simp -implicitDefEqProofs only [dispatch_array]
        have h0 : arrIndex ps 0 = ps[0] := arrIndex_of_lt ps hps0
        rw [arr_index_run (by rfl) hqg, h0, hp0]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hp0g, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [hlh', hash_lookup_run (st := ⟨E0.set "w" (.ref "Array" q), s.out, s.heap, st.frames⟩) hhs hlk0]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_hash]
        rw [hash_set (st := ⟨E0.set "w" (.ref "Array" q), s.out, s.heap, st.frames⟩) hgs rfl]
        simp -implicitDefEqProofs only [retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ga)) rfl _, ho, ?_, ?_⟩
        · show restoreVars E0 ["w"] (E0.set "w" (.ref "Array" q)) :: st.frames = E0 :: st.frames
          rw [restore_set_of_none (by simp [E0, List.lookup])]
        · simp -implicitDefEqProofs only [St.setHeap]
          rw [HashSliceConsSetHash.hashGet_set_self' (HashSliceConsSetHash.hashGet_lt' hgs), consLastFirst_succ, Nat.add_zero, hpl,
            show i + (K - 1) = i + K - 1 by omega])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, -, ho, hfr, hgs⟩ | ⟨e, rfl, hf⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H4, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨ga, { s' with env := E0, frames := st.frames }, ?_, hgs, ho⟩
      simp [bindO, E0, Env.lookup, List.lookup]
    · exact hf.elim
  obtain ⟨ga, S2, hb, hga, ho⟩ := hb
  exact ⟨ga, _, table_call (m := HashSliceConsLookupHash.«hash_cons_lookup_hash») rfl rfl hb, hga, ho⟩

/-!
### キーは重ならないので、`g` の組は対応を順に並べたもの

受け手の Hash のキーは重ならないので（`hnd`）、区切りの最初の組のキー・窓の最後の組のキーもどれも違う。`hashInsert` は毎回末尾に
足すだけで（`HashSliceConsSetHash.foldl_hashInsert_fresh`）、`g` の組は区切り・窓の順に並べた対応そのものになる。HashSliceConsSetHash の系と違い、
キーが違うことは前提に足さず、`hnd` から出す。
-/

/-- キーが重ならない組の列の、整数のキーを返す関数 `kf` は、組の数より小さい添字で単射。 -/
theorem kf_inj {es : List (Value × Value)} {kf : Nat → Int} (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hnd : (es.map Prod.fst).Nodup) {i j : Nat} (hi : i < es.length) (hj : j < es.length) (h : kf i = kf j) : i = j := by
  have he : (es.map Prod.fst)[i]'(by simpa using hi) = (es.map Prod.fst)[j]'(by simpa using hj) := by
    simp -implicitDefEqProofs only [List.getElem_map, hkey i hi, hkey j hj, h]
  exact hnd.eq_of_getElem_eq _ _ he

/-- **`hash_slice_lookup_hash` の系**: `g` の組は、`j` 番目の区切りの最初のキーから最後の組の値への対応を区切りの順に並べたもの。 -/
theorem hash_slice_lookup_hash_call_list (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k : Int) (c : Ctx)
    (st : St) (kf vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j)) (hnd : (es.map Prod.fst).Nodup)
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ g st', table lhMs (kk + 8) "hash_slice_lookup_hash" [.ref "Hash" ha, .int k] c st =
      (.ok (.ref "Hash" g), st') ∧
      hashGet st'.heap g = some ((List.range (sliceLen es.length k.toNat)).map fun j =>
        (Value.int (kf (j * k.toNat)),
          Value.int (vf (j * k.toNat + min k.toNat (es.length - j * k.toNat) - 1))), .nil, 0) ∧
      st'.out = st.out := by
  obtain ⟨g, st', h1, h2, h3⟩ := hash_slice_lookup_hash_call kk ha es d n k c st kf vf hh hkey hv hnd hk hk' hfuel
  refine ⟨g, st', h1, ?_, h3⟩
  have hK : 0 < k.toNat := by omega
  rw [h2, sliceFirstLast, HashSliceConsSetHash.foldl_hashInsert_fresh (fun j => kf (j * k.toNat)) _ _ (fun i j hi hj he => by
    have hi' := HashSliceConsSetHash.slice_pos hK hi
    have hj' := HashSliceConsSetHash.slice_pos hK hj
    exact Nat.eq_of_mul_eq_mul_right hK (kf_inj hkey hnd (by omega) (by omega) he))]

/-- **`hash_cons_lookup_hash` の系**: `g` の組は、`j` 番目の窓の最後のキーから最初の組の値への対応を窓の順に並べたもの。 -/
theorem hash_cons_lookup_hash_call_list (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k : Int) (c : Ctx)
    (st : St) (kf vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j)) (hnd : (es.map Prod.fst).Nodup)
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ g st', table lhMs (kk + 8) "hash_cons_lookup_hash" [.ref "Hash" ha, .int k] c st =
      (.ok (.ref "Hash" g), st') ∧
      hashGet st'.heap g = some ((List.range (es.length + 1 - k.toNat)).map fun j =>
        (Value.int (kf (j + k.toNat - 1)), Value.int (vf j)), .nil, 0) ∧
      st'.out = st.out := by
  obtain ⟨g, st', h1, h2, h3⟩ := hash_cons_lookup_hash_call kk ha es d n k c st kf vf hh hkey hv hnd hk hk' hfuel
  refine ⟨g, st', h1, ?_, h3⟩
  rw [h2, consLastFirst, HashSliceConsSetHash.foldl_hashInsert_fresh (fun j => kf (j + k.toNat - 1)) _ _
    (fun i j hi hj he => by have := kf_inj hkey hnd (by omega) (by omega) he; omega)]

end SpinelSem.Specs.HashSliceConsLookupHash
