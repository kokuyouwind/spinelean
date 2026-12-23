import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceConsSetHash
import SpinelSem.HashSliceConsWiRevLemmas
import SpinelSem.HashSliceConsContentsLemmas
import SpinelSem.ArrFindLemmas
import SpinelSem.ExcLemmas

/-!
# tests/programs/hash_slice_cons_set_hash.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceConsSetHash.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceConsSetHash.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceConsSetHash.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceConsSetHash

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_cons_set_hash.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceConsSetHash.program =
      { stdout := "{1 => 2, 3 => 2, 9 => 1}\n{1 => 2}\n{}\n{10 => 3, 40 => 1}\n{1 => -4, 5 => 6, 3 => -8, 7 => 1}\n{}\n{}\n{10 => 1, 20 => -300, 30 => 3, 40 => 4}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_slice_cons_set_hash.rb のメソッド表。 -/
def shMs : Methods := [HashSliceConsSetHash.«hash_slice_heads», HashSliceConsSetHash.«hash_cons_tails»]

theorem shMs_nodef (f : String) (hf : f ∈ ["Hash#each_slice&", "Hash#each_cons&"]) : NoDef shMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Hash の区切り・窓ごとに、外のブロックが別の Hash に `g[キー] = 値` と書く

どちらのメソッドも、空の Hash `g` を作り、区切り・窓 `w` ごとに `g[w[0][0]] = …` と書く。外は、`each_slice` なら
`hash_each_slice_stopsET`、`each_cons` なら `hash_each_cons_stopsET` で、ブロックが書き換えてよい番地は `g` の Hash だけ
（回しているあいだ一時的に書き換わる受け手の Hash の番地とは別）。`g` の組は、区切り・窓ごとの `hashInsert` を前から順に
重ねたもの（同じキーが2回来れば後の値、`Hash#[]=` と同じ）。
-/

/-- **`S` 個の区切り（`j` 番目の区切りは `j * K` 番目から `min K (L - j * K)` 個）について、区切りの最初の組のキー
`kf (j * K)` から区切りの長さへの対応を、前の区切りから順に `hashInsert` で書いた組の列**。 -/
def sliceHeads (kf : Nat → Int) (L K S : Nat) : List (Value × Value) :=
  (List.range S).foldl (fun es j => hashInsert es (.int (kf (j * K))) (.int ((min K (L - j * K) : Nat) : Int))) []

/-- **`S` 個の窓（`j` 番目の窓は `j` 番目から `K` 個）について、窓の最初の組のキー `kf j` から最後の組の値 `vf (j + K - 1)`
への対応を、前の窓から順に `hashInsert` で書いた組の列**。 -/
def consTails (kf vf : Nat → Int) (K S : Nat) : List (Value × Value) :=
  (List.range S).foldl (fun es j => hashInsert es (.int (kf j)) (.int (vf (j + K - 1)))) []

theorem sliceHeads_succ (kf : Nat → Int) (L K S : Nat) :
    sliceHeads kf L K (S + 1) =
      hashInsert (sliceHeads kf L K S) (.int (kf (S * K))) (.int ((min K (L - S * K) : Nat) : Int)) := by
  simp [sliceHeads, List.range_succ, List.foldl_append]

theorem consTails_succ (kf vf : Nat → Int) (K S : Nat) :
    consTails kf vf K (S + 1) = hashInsert (consTails kf vf K S) (.int (kf S)) (.int (vf (S + K - 1))) := by
  simp [consTails, List.range_succ, List.foldl_append]

theorem hashGet_lt' {h : Heap} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat}
    (ha : hashGet h a = some (es, d, n)) : a < h.length := by
  refine Nat.lt_of_not_le (fun hc => ?_)
  simp [hashGet, List.getElem?_eq_none hc] at ha

theorem HeapUpd.hashGet' {W : Nat → Prop} {H H' : Heap} {b : Nat} {es : List (Value × Value)} {d : Value} {n : Nat}
    (hu : HeapUpd W H H') (hb : ¬ W b) (ha : hashGet H b = some (es, d, n)) : hashGet H' b = some (es, d, n) := by
  have hl := hashGet_lt' ha
  unfold SpinelSem.hashGet at ha ⊢; rw [hu.2 b hl hb]; exact ha

theorem hashGet_set_self' {H : Heap} {b : Nat} (hb : b < H.length) (o : List (Value × Value)) (d : Value) (n : Nat) :
    hashGet (H.set b (.hash o d n)) b = some (o, d, n) := by
  simp [hashGet, hb]

/-- 区切りの数より前の区切りは空でない。 -/
theorem slice_pos {L K i : Nat} (hK : 0 < K) (hi : i < sliceLen L K) : 0 < min K (L - i * K) := by
  have h1 : (i + 1) * K ≤ L + K - 1 := (Nat.le_div_iff_mul_le hK).1 hi
  rw [Nat.add_mul, Nat.one_mul] at h1
  exact Nat.lt_min.2 ⟨hK, by omega⟩

/-- 組の配列の関係（`assocR`）から、組の番地が `g` の Hash と別で、中身が整数の組であることを取り出す。 -/
theorem assocR_kv' {es : List (Value × Value)} {L0 ga j : Nat} {H : Heap} {v : Value} {kf vf : Nat → Int}
    (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hga : ga < L0) (hr : assocR es L0 j H v) :
    ∃ p, v = .ref "Array" p ∧ p ≠ ga ∧ arrGet H p = some [.int (kf j), .int (vf j)] := by
  obtain ⟨p, kv, he, hpv, hpL, hpg⟩ := hr
  have hjt : j < es.length := (List.getElem?_eq_some_iff.1 he).1
  have hkv : kv = es[j] := by
    rw [List.getElem?_eq_getElem hjt] at he
    exact (Option.some.inj he).symm
  subst hkv
  exact ⟨p, hpv, by omega, by rw [hpg, hkey _ hjt, hv _ hjt]⟩

/-- **`hash_slice_heads` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）のキーが整数 `kf j`、値が整数 `vf j` のとき、
`hash_slice_heads(h, k)` は新しい Hash を返し、その組は、組を `k` 個ずつに区切った `sliceLen L k` 個の区切りのそれぞれで、
最初の組のキーから区切りの長さへの対応を前から順に書いたもの（`sliceHeads`）、既定値は nil。出力は変えない。前提は、
`0 < k < 2^62`（`each_slice` の引数の範囲）と、`L` が繰り返しの上限より小さいこと。 -/
theorem hash_slice_heads_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k : Int) (c : Ctx)
    (st : St) (kf vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ g st', table shMs (kk + 8) "hash_slice_heads" [.ref "Hash" ha, .int k] c st =
      (.ok (.ref "Hash" g), st') ∧
      hashGet st'.heap g = some (sliceHeads kf es.length k.toNat (sliceLen es.length k.toNat), .nil, 0) ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel ⊢
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen L K = S := ⟨_, rfl⟩
  rw [hSd]
  have hal : ha < st.heap.length := hashGet_lt' hh
  have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  have hb : ∃ ga S2, denote (table shMs (kk + 7)) HashSliceConsSetHash.«hash_slice_heads».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.ref "Hash" ga), S2) ∧ hashGet S2.heap ga = some (sliceHeads kf L K S, .nil, 0) ∧ S2.out = st.out := by
    rw [HashSliceConsSetHash.Code.«hash_slice_heads_eq»]
    simp -implicitDefEqProofs only [HashSliceConsSetHash.Code.«hash_slice_heads», RubyM.bind_run]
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
    have hga0 : hashGet H4 ga = some (sliceHeads kf L K 0, .nil, 0) := by simp [H4, ga, hashGet, sliceHeads]
    let J : Nat → St → Prop := fun i s =>
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧ hashGet s.heap ga = some (sliceHeads kf L K i, .nil, 0)
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_slice_stopsET (W := (· = ga)) (k := kk + 4) (a := ha) (h := H4)
      (shMs_nodef _ (by simp)) hK hK' (by rw [hL]; exact hfuel) (by simp -implicitDefEqProofs only [ga]; omega)
      (fun j hj => by simp -implicitDefEqProofs only [H4, ga, List.length_append, List.length_singleton] at hj ⊢; omega)
      (hashGet_append_left hh)
      Y { env := E0, out := st.out, heap := H4, frames := E0 :: st.frames } J (fun _ _ => False) trivial
      (HeapUpd.refl _ _) (fun i s e h => h)
      (fun i s t h hT => ⟨h.1, h.2.1, HeapUpd.hashGet' hT (by simp -implicitDefEqProofs only [ga]; omega) h.2.2⟩)
      (fun _ _ _ h _ _ => h) ⟨rfl, rfl, hga0⟩
      (by
        intro i hil s v ⟨ho, hfr, hgs⟩ _ hR
        rw [hL, hSd] at hil
        obtain ⟨q, ps, rfl, hqL, hqg, hpl, hp⟩ := hR
        rw [hL] at hpl
        have hps0 : 0 < ps.length := by rw [hpl]; exact slice_pos hK (by rw [hSd]; exact hil)
        obtain ⟨p0, hp0, -, hp0g⟩ := assocR_kv' (ga := ga) hkey hv (by simp [H4, ga]) (hp 0 hps0)
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E0.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        simp -implicitDefEqProofs only [hbind]
        have hlw : (E0.set "w" (.ref "Array" q)).lookup "w" = .ref "Array" q := Env.lookup_set_self _ _ _
        have hlg : (E0.set "w" (.ref "Array" q)).lookup "g" = .ref "Hash" ga := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E0, Env.lookup, List.lookup]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hlw, hlg, bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
        have h0 : arrIndex ps 0 = ps[0] := arrIndex_of_lt ps hps0
        rw [arr_index_run (by rfl) hqg, h0, hp0]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hp0g, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [hlw]
        simp -implicitDefEqProofs only [dispatch_array]
        have hlen : arraySendO c.mode q "length" [] ⟨E0.set "w" (.ref "Array" q), s.out, s.heap, st.frames⟩ =
            (.ok (.int ps.length), ⟨E0.set "w" (.ref "Array" q), s.out, s.heap, st.frames⟩) := by
          have hqg1 : arrGet (⟨E0.set "w" (.ref "Array" q), s.out, s.heap, st.frames⟩ : St).heap q = some ps := hqg
          simp [arraySendO, hqg1]
        rw [hlen]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_hash]
        rw [hash_set (st := ⟨E0.set "w" (.ref "Array" q), s.out, s.heap, st.frames⟩) hgs rfl]
        simp -implicitDefEqProofs only [retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ga)) rfl _, ho, ?_, ?_⟩
        · show restoreVars E0 ["w"] (E0.set "w" (.ref "Array" q)) :: st.frames = E0 :: st.frames
          rw [restore_set_of_none (by simp [E0, List.lookup])]
        · simp -implicitDefEqProofs only [St.setHeap]
          rw [hashGet_set_self' (hashGet_lt' hgs), sliceHeads_succ, ← hpl, Nat.add_zero])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, -, ho, hfr, hgs⟩ | ⟨e, rfl, hf⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H4, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨ga, { s' with env := E0, frames := st.frames }, ?_, hgs, ho⟩
      simp [bindO, E0, Env.lookup, List.lookup]
    · exact hf.elim
  obtain ⟨ga, S2, hb, hga, ho⟩ := hb
  exact ⟨ga, _, table_call (m := HashSliceConsSetHash.«hash_slice_heads») rfl rfl hb, hga, ho⟩

/-- **`hash_cons_tails` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）のキーが整数 `kf j`、値が整数 `vf j` のとき、
`hash_cons_tails(h, k)` は新しい Hash を返し、その組は、`L + 1 - k` 個の窓（`j` 番目から `k` 個の組）のそれぞれで、
最初の組のキーから最後の組の値への対応を前から順に書いたもの（`consTails`）、既定値は nil。出力は変えない。前提は、
`0 < k < 2^62`（`each_cons` の引数の範囲）と、`L` が繰り返しの上限より小さいこと。 -/
theorem hash_cons_tails_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k : Int) (c : Ctx)
    (st : St) (kf vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ g st', table shMs (kk + 8) "hash_cons_tails" [.ref "Hash" ha, .int k] c st =
      (.ok (.ref "Hash" g), st') ∧
      hashGet st'.heap g = some (consTails kf vf k.toNat (es.length + 1 - k.toNat), .nil, 0) ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel ⊢
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  rw [hSd]
  have hal : ha < st.heap.length := hashGet_lt' hh
  have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  have hb : ∃ ga S2, denote (table shMs (kk + 7)) HashSliceConsSetHash.«hash_cons_tails».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.ref "Hash" ga), S2) ∧ hashGet S2.heap ga = some (consTails kf vf K S, .nil, 0) ∧ S2.out = st.out := by
    rw [HashSliceConsSetHash.Code.«hash_cons_tails_eq»]
    simp -implicitDefEqProofs only [HashSliceConsSetHash.Code.«hash_cons_tails», RubyM.bind_run]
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
    have hga0 : hashGet H4 ga = some (consTails kf vf K 0, .nil, 0) := by simp [H4, ga, hashGet, consTails]
    let J : Nat → St → Prop := fun i s =>
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧ hashGet s.heap ga = some (consTails kf vf K i, .nil, 0)
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_cons_stopsET (W := (· = ga)) (k := kk + 4) (a := ha) (h := H4)
      (shMs_nodef _ (by simp)) hK hK' (by rw [hL]; exact hfuel) (by simp -implicitDefEqProofs only [ga]; omega)
      (fun j hj => by simp -implicitDefEqProofs only [H4, ga, List.length_append, List.length_singleton] at hj ⊢; omega)
      (hashGet_append_left hh)
      Y { env := E0, out := st.out, heap := H4, frames := E0 :: st.frames } J (fun _ _ => False) trivial
      (HeapUpd.refl _ _) (fun i s e h => h)
      (fun i s t h hT => ⟨h.1, h.2.1, HeapUpd.hashGet' hT (by simp -implicitDefEqProofs only [ga]; omega) h.2.2⟩)
      (fun _ _ _ h _ _ => h) ⟨rfl, rfl, hga0⟩
      (by
        intro i hil s v ⟨ho, hfr, hgs⟩ _ hR
        rw [hL, hSd] at hil
        obtain ⟨q, ps, rfl, hqL, hqg, hpl, hp⟩ := hR
        have hps0 : 0 < ps.length := by rw [hpl]; exact hK
        obtain ⟨p0, hp0, -, hp0g⟩ := assocR_kv' (ga := ga) hkey hv (by simp [H4, ga]) (hp 0 hps0)
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E0.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        simp -implicitDefEqProofs only [hbind]
        have hlw : (E0.set "w" (.ref "Array" q)).lookup "w" = .ref "Array" q := Env.lookup_set_self _ _ _
        have hlg : (E0.set "w" (.ref "Array" q)).lookup "g" = .ref "Hash" ga := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E0, Env.lookup, List.lookup]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hlw, hlg, bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
        have h0 : arrIndex ps 0 = ps[0] := arrIndex_of_lt ps hps0
        rw [arr_index_run (by rfl) hqg, h0, hp0]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hp0g, arrIndex_pair_zero]
        obtain ⟨p1, hp1, -, hp1g⟩ := assocR_kv' (ga := ga) hkey hv (by simp [H4, ga]) (hp (K - 1) (by omega))
        have h1 : arrIndex ps (-1) = ps[K - 1]'(by omega) := by
          simp -implicitDefEqProofs only [arrIndex, normIndex, hpl]
          have : (-1 : Int) + (K : Int) = ((K - 1 : Nat) : Int) := by omega
          simp -implicitDefEqProofs only [show (-1 : Int) < 0 by decide, ↓reduceIte, this]
          simp [show K - 1 < K by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show K - 1 < ps.length by omega)]
        have hneg : Fits c.mode (-1) := fits_of_le (by decide) (by decide)
        simp -implicitDefEqProofs only [bindO_ok]
        rw [hlw]
        simp -implicitDefEqProofs only [dispatch_array, lit_run hneg, bindO_ok]
        rw [arr_index_run (by rfl) hqg, h1, hp1]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array, lit_run hone]
        rw [arr_index_run (by rfl) hp1g, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_hash]
        rw [hash_set (st := ⟨E0.set "w" (.ref "Array" q), s.out, s.heap, st.frames⟩) hgs rfl]
        simp -implicitDefEqProofs only [retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ga)) rfl _, ho, ?_, ?_⟩
        · show restoreVars E0 ["w"] (E0.set "w" (.ref "Array" q)) :: st.frames = E0 :: st.frames
          rw [restore_set_of_none (by simp [E0, List.lookup])]
        · simp -implicitDefEqProofs only [St.setHeap]
          rw [hashGet_set_self' (hashGet_lt' hgs), consTails_succ, Nat.add_zero, show i + (K - 1) = i + K - 1 by omega])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, -, ho, hfr, hgs⟩ | ⟨e, rfl, hf⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H4, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨ga, { s' with env := E0, frames := st.frames }, ?_, hgs, ho⟩
      simp [bindO, E0, Env.lookup, List.lookup]
    · exact hf.elim
  obtain ⟨ga, S2, hb, hga, ho⟩ := hb
  exact ⟨ga, _, table_call (m := HashSliceConsSetHash.«hash_cons_tails») rfl rfl hb, hga, ho⟩


/-!
### キーが重ならないとき

区切り・窓の最初の組のキーがどれも違えば（受け手の Hash のキーは違うので、`kf` が単射ならそうなる）、`hashInsert` は毎回末尾に足すだけで、
`g` の組は区切り・窓の順に並べた対応そのものになる。
-/

theorem hashLookup_int_map_none (f : Nat → Int) (w : Nat → Value) (S : Nat) (x : Int) (hx : ∀ j < S, f j ≠ x) :
    hashLookup ((List.range S).map fun j => (Value.int (f j), w j)) (.int x) = none := by
  simp -implicitDefEqProofs only [hashLookup, List.map_map]
  apply List.lookup_eq_none_iff.2
  intro p hp
  simp -implicitDefEqProofs only [List.mem_map, List.mem_range, Function.comp_apply] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  have := hx j hj
  simp -implicitDefEqProofs only [keyNorm, bne_iff_ne, ne_eq, Value.int.injEq]
  exact fun h => this h.symm

/-- **`hashInsert` を重ねた組の列**: キー `f j` がどれも違えば、組を順に並べたものと同じ。 -/
theorem foldl_hashInsert_fresh (f : Nat → Int) (w : Nat → Value) (S : Nat)
    (hf : ∀ i j, i < S → j < S → f i = f j → i = j) :
    (List.range S).foldl (fun es j => hashInsert es (.int (f j)) (w j)) [] =
      (List.range S).map fun j => (Value.int (f j), w j) := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [List.range_succ, List.foldl_append, ih (fun i j hi hj h => hf i j (by omega) (by omega) h)]
    simp -implicitDefEqProofs only [List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil]
    have hn : hashLookup ((List.range S).map fun j => (Value.int (f j), w j)) (.int (f S)) = none :=
      hashLookup_int_map_none f w S _ (fun j hj h => by have := hf j S (by omega) (by omega) h; omega)
    simp [hashInsert, hn]

/-- **`hash_slice_heads` の系**: 区切りの最初の組のキー `kf (j * k)` がどれも違えば、`g` の組は `j` 番目の区切りの
最初のキーから区切りの長さへの対応を区切りの順に並べたもの。 -/
theorem hash_slice_heads_call_fresh (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k : Int) (c : Ctx)
    (st : St) (kf vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hinj : ∀ i j, i < sliceLen es.length k.toNat → j < sliceLen es.length k.toNat →
      kf (i * k.toNat) = kf (j * k.toNat) → i = j) :
    ∃ g st', table shMs (kk + 8) "hash_slice_heads" [.ref "Hash" ha, .int k] c st =
      (.ok (.ref "Hash" g), st') ∧
      hashGet st'.heap g = some ((List.range (sliceLen es.length k.toNat)).map fun j =>
        (Value.int (kf (j * k.toNat)), Value.int ((min k.toNat (es.length - j * k.toNat) : Nat) : Int)), .nil, 0) ∧
      st'.out = st.out := by
  obtain ⟨g, st', h1, h2, h3⟩ := hash_slice_heads_call kk ha es d n k c st kf vf hh hkey hv hk hk' hfuel
  refine ⟨g, st', h1, ?_, h3⟩
  rw [h2, sliceHeads, foldl_hashInsert_fresh (fun j => kf (j * k.toNat)) _ _ hinj]

/-- **`hash_cons_tails` の系**: 窓の最初の組のキー `kf j` がどれも違えば、`g` の組は `j` 番目の窓の最初のキーから
最後の組の値への対応を窓の順に並べたもの。 -/
theorem hash_cons_tails_call_fresh (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k : Int) (c : Ctx)
    (st : St) (kf vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hinj : ∀ i j, i < es.length + 1 - k.toNat → j < es.length + 1 - k.toNat → kf i = kf j → i = j) :
    ∃ g st', table shMs (kk + 8) "hash_cons_tails" [.ref "Hash" ha, .int k] c st =
      (.ok (.ref "Hash" g), st') ∧
      hashGet st'.heap g = some ((List.range (es.length + 1 - k.toNat)).map fun j =>
        (Value.int (kf j), Value.int (vf (j + k.toNat - 1))), .nil, 0) ∧
      st'.out = st.out := by
  obtain ⟨g, st', h1, h2, h3⟩ := hash_cons_tails_call kk ha es d n k c st kf vf hh hkey hv hk hk' hfuel
  refine ⟨g, st', h1, ?_, h3⟩
  rw [h2, consTails, foldl_hashInsert_fresh kf _ _ hinj]

end SpinelSem.Specs.HashSliceConsSetHash
