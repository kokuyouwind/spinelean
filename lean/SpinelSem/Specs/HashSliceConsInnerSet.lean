import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceConsInnerSet
import SpinelSem.ElemsEachSetLemmas
import SpinelSem.HashSliceConsWiRevLemmas
import SpinelSem.HashSliceConsContentsLemmas
import SpinelSem.ExcLemmas

/-!
# tests/programs/hash_slice_cons_inner_set.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceConsInnerSet.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceConsInnerSet.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceConsInnerSet.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceConsInnerSet

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_cons_inner_set.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceConsInnerSet.program =
      { stdout := "{1 => 2, 3 => 6, 9 => 1}\n{1 => 2, 3 => 4}\n{}\n{10 => 1, 40 => 4}\n{2 => 1, 6 => 3}\n{2 => 3}\n{}\n{1 => 10}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_slice_cons_inner_set.rb のメソッド表。 -/
def isMs : Methods := [HashSliceConsInnerSet.«hash_slice_inner_set», HashSliceConsInnerSet.«hash_cons_inner_set»]

theorem isMs_nodef (f : String) (hf : f ∈ ["Hash#each_slice&", "Hash#each_cons&"]) : NoDef isMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Hash の区切り・窓ごとに、値が負の組の手前までの対応を別の Hash に書く

どちらのメソッドも、区切り・窓 `w` を `w.each { |kv| break if kv[1] < 0; g[…] = … }` で回す。`hash_slice_inner_set` はキーから値へ、
`hash_cons_inner_set` は値からキーへの対応を書く。区切り・窓の中は `win_set_kv`（内は `elems_each_hset_untilN`）。外は、
`each_slice` なら `hash_each_slice_stopsET`、`each_cons` なら `hash_each_cons_stopsET` で、ブロックが書き換えてよい番地は
`g` の Hash だけ（回しているあいだ一時的に書き換わる受け手の Hash の番地とは別）。
-/

/-- **`a` 番目から `len` 個の組のうち、書く組の数**: 前から値 `vf` が 0 以上で続く組の数。 -/
def leadNonneg (vf : Nat → Int) (a len : Nat) : Nat :=
  leadCount (fun x => decide (0 ≤ vf x)) a len

/-- **`S` 個の区切り（`j` 番目の区切りは `j * K` 番目から `min K (L - j * K)` 個）で、前から値が 0 以上で続く組のキーから値への対応を、
前の区切りから順に書いた組の列**。 -/
def sliceInner (kf vf : Nat → Int) (L K S : Nat) : List (Value × Value) :=
  (List.range S).foldl (fun es j =>
    setL es (fun x => .int (kf x)) (fun x => .int (vf x)) (j * K) (leadNonneg vf (j * K) (min K (L - j * K)))) []

/-- **`S` 個の窓（`j` 番目の窓は `j` 番目から `K` 個）で、前から値が 0 以上で続く組の値からキーへの対応を、前の窓から順に書いた
組の列**。 -/
def consInner (kf vf : Nat → Int) (K S : Nat) : List (Value × Value) :=
  (List.range S).foldl (fun es j =>
    setL es (fun x => .int (vf x)) (fun x => .int (kf x)) j (leadNonneg vf j K)) []

theorem sliceInner_succ (kf vf : Nat → Int) (L K S : Nat) :
    sliceInner kf vf L K (S + 1) =
      setL (sliceInner kf vf L K S) (fun x => .int (kf x)) (fun x => .int (vf x)) (S * K)
        (leadNonneg vf (S * K) (min K (L - S * K))) := by
  simp [sliceInner, List.range_succ, List.foldl_append]

theorem consInner_succ (kf vf : Nat → Int) (K S : Nat) :
    consInner kf vf K (S + 1) =
      setL (consInner kf vf K S) (fun x => .int (vf x)) (fun x => .int (kf x)) S (leadNonneg vf S K) := by
  simp [consInner, List.range_succ, List.foldl_append]

/-- `kv[0]`（`kv` が整数の組の配列のとき）。 -/
theorem kv_get0 {call : Callee} {c : Ctx} {s : St} {p : Nat} {x y : Int}
    (hl : s.env.lookup "kv" = .ref "Array" p) (hp : arrGet s.heap p = some [.int x, .int y]) :
    (do dispatch call (← var "kv") "[]" [← lit 0] : RubyM Value) c s = (.ok (.int x), s) := by
  simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hl, bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
  rw [arr_index_run (by rfl) hp, arrIndex_pair_zero]

/-- `kv[1]`（`kv` が整数の組の配列のとき）。 -/
theorem kv_get1 {call : Callee} {c : Ctx} {s : St} {p : Nat} {x y : Int}
    (hl : s.env.lookup "kv" = .ref "Array" p) (hp : arrGet s.heap p = some [.int x, .int y]) :
    (do dispatch call (← var "kv") "[]" [← lit 1] : RubyM Value) c s = (.ok (.int y), s) := by
  have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hl, bindO_ok, lit_run hone, dispatch_array]
  rw [arr_index_run (by rfl) hp, arrIndex_pair_one]

/-- **外のブロックの1回分**: 外の環境 `E0`（`g` が番地 `ga` の Hash を指し、`kv` を持たない）に区切り・窓の配列（番地 `q`、
`t` 番目は、`g` の Hash と別の番地の、整数の組 `[kf (a + t), vf (a + t)]` の配列）を `w` として束ね、
`w.each { |kv| break if kv[1] < 0; g[ke] = ge }` を走らせると、前から値が 0 以上で続く組について、`ke` の値（組から `fk` で決まる整数）
から `ge` の値（`fv` で決まる整数）への対応を `g` の Hash に順に書く。環境・出力・frames は変えない。 -/
theorem win_set_kv {call : Callee} {c : Ctx} {E0 : Env} {F : List Env} {out : List String} {H : Heap} {ga q : Nat}
    {es0 : List (Value × Value)} {ps : List Value} {kf vf : Nat → Int} {a : Nat} {fk fv : Int → Int → Int}
    {ke ge : RubyM Value}
    (hke : ∀ (s : St) p x y, s.env.lookup "kv" = .ref "Array" p → arrGet s.heap p = some [.int x, .int y] →
      ke c s = (.ok (.int (fk x y)), s))
    (hge : ∀ (s : St) p x y, s.env.lookup "kv" = .ref "Array" p → arrGet s.heap p = some [.int x, .int y] →
      ge c s = (.ok (.int (fv x y)), s))
    (hq : arrGet H q = some ps)
    (hps : ∀ t (ht : t < ps.length), ∃ p, ps[t] = .ref "Array" p ∧ p ≠ ga ∧
      arrGet H p = some [.int (kf (a + t)), .int (vf (a + t))])
    (hga : hashGet H ga = some (es0, .nil, 0)) (hqg : q ≠ ga) (hg : E0.lookup "g" = .ref "Hash" ga)
    (hy : ∀ x ∈ E0, x.1 ≠ "kv") (hfuel : ps.length < c.fuel) :
    ∃ v, sendBlock call (.ref "Array" q) "each" [] (blockM ["kv"] ["kv"] (do
        let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
            breakM .nil
          ) else (do
            pure .nil
          )
        dispatch call (← var "g") "[]=" [← ke, ← ge])) c
      { env := E0.set "w" (.ref "Array" q), out := out, heap := H, frames := F } =
      (.ok v, { env := E0.set "w" (.ref "Array" q), out := out,
                heap := H.set ga (.hash (setL es0 (fun x => .int (fk (kf x) (vf x))) (fun x => .int (fv (kf x) (vf x))) a
          (leadNonneg vf a ps.length)) .nil 0), frames := F }) := by
  obtain ⟨Ex, hEx⟩ : ∃ Ex, E0.set "w" (.ref "Array" q) = Ex := ⟨_, rfl⟩
  rw [hEx]
  have hlg : Ex.lookup "g" = .ref "Hash" ga := by rw [← hEx, Env.lookup_set_of_ne _ _ (by decide)]; exact hg
  have hEy : ∀ x ∈ Ex, x.1 ≠ "kv" := by
    intro z hz
    rw [← hEx] at hz
    simp -implicitDefEqProofs only [Env.set, List.mem_cons, List.mem_filter] at hz
    rcases hz with rfl | ⟨hz, -⟩
    · simp
    · exact hy z hz
  let kg : Nat → Value := fun x => .int (fk (kf x) (vf x))
  let vg : Nat → Value := fun x => .int (fv (kf x) (vf x))
  let u0 := leadNonneg vf a ps.length
  obtain ⟨hlead, hnext⟩ := leadCount_spec (fun x => decide (0 ≤ vf x)) a ps.length
  have hu0 : u0 ≤ ps.length := leadCount_le _ _ _
  let cbN : RubyM Value := do
    if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy
    then breakM .nil else pure .nil
  have hget : ∀ t (ht : t < ps.length), ∃ p, ps[t] = .ref "Array" p ∧
      arrGet (H.set ga (.hash (setL es0 kg vg a t) .nil 0)) p = some [.int (kf (a + t)), .int (vf (a + t))] := by
    intro t ht
    obtain ⟨p, hpt, hpg, hpa⟩ := hps t ht
    exact ⟨p, hpt, by rw [arrGet_set_ne (Ne.symm hpg)]; exact hpa⟩
  have heval : ∀ t (ht : t < ps.length),
      cbN c (hsetStN "kv" Ex H ga es0 .nil kg vg a t ps[t] out F) =
      if vf (a + t) < 0 then (.error (.brk .nil), hsetStN "kv" Ex H ga es0 .nil kg vg a t ps[t] out F)
      else (.ok .nil, hsetStN "kv" Ex H ga es0 .nil kg vg a t ps[t] out F) := by
    intro t ht
    obtain ⟨p, hpt, hpg⟩ := hget t ht
    have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    have hkp : (Ex.set "kv" (.ref "Array" p)).lookup "kv" = .ref "Array" p := Env.lookup_set_self _ _ _
    simp -implicitDefEqProofs only [cbN, hsetStN, hpt, RubyM.bind_run, var_run, hkp, bindO_ok, lit_run hone, dispatch_array]
    rw [arr_index_run (by rfl) hpg, arrIndex_pair_one]
    simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode)]
    rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
    simp -implicitDefEqProofs only [liftE, bindO_ok]
    by_cases hg : vf (a + t) < 0
    · simp [hg, Value.truthy, breakM_run]
    · simp [hg, Value.truthy]
  have hkv : ∀ t (ht : t < ps.length),
      (hsetStN "kv" Ex H ga es0 .nil kg vg a t ps[t] out F).env.lookup "kv" = .ref "Array" (Classical.choose (hget t ht)) ∧
      arrGet (hsetStN "kv" Ex H ga es0 .nil kg vg a t ps[t] out F).heap (Classical.choose (hget t ht)) =
        some [.int (kf (a + t)), .int (vf (a + t))] := by
    intro t ht
    obtain ⟨hpt, hpg⟩ := Classical.choose_spec (hget t ht)
    exact ⟨by rw [Env.lookup_set_self]; exact hpt, hpg⟩
  obtain ⟨vin, hin, -, -⟩ := elems_each_hset_untilN (y := "kv") (by decide) (call := call) (c := c) (H := H)
    (out := out) (frames := F) (E := Ex) (es := es0) (d := .nil) (kg := kg) (vg := vg) (a := a) (u0 := u0)
    (cb := cbN) (ke := ke) (ge := ge) (w := .nil) hq hga hqg hu0
    (fun t ht hlt => ⟨.nil, by
      rw [heval t ht]
      have := hlead t hlt
      simp -implicitDefEqProofs only [decide_eq_true_eq] at this
      simp [show ¬ vf (a + t) < 0 by omega]⟩)
    (fun h => by
      rw [heval _ h]
      have := hnext h
      simp -implicitDefEqProofs only [decide_eq_false_iff_not, Int.not_le] at this
      simp [u0, leadNonneg, this])
    (fun t ht _ => hke _ _ _ _ (hkv t ht).1 (hkv t ht).2)
    (fun t ht _ => hge _ _ _ _ (hkv t ht).1 (hkv t ht).2)
    (fun _ _ => rfl) hlg hEy hfuel
  simp -implicitDefEqProofs only [cbN, bind_assoc, RubyM.ite_bind, blockM] at hin
  exact ⟨vin, hin⟩

/-- 組の配列の関係（`assocR`）から、組の番地が `g` の Hash と別で、中身が整数の組であることを取り出す。 -/
theorem assocR_kv_g {es : List (Value × Value)} {L0 ga j : Nat} {H : Heap} {v : Value} {kf vf : Nat → Int}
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

/-- **`hash_slice_inner_set` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）のキーが整数 `kf j`、値が整数 `vf j` のとき、
`hash_slice_inner_set(h, k)` は新しい Hash を返し、その組は、組を `k` 個ずつに区切った `sliceLen L k` 個の区切りのそれぞれで、
前から値が 0 以上で続く組のキーから値への対応を、前の区切りから順に書いたもの（`sliceInner`）、既定値は nil。出力は変えない。
前提は、`0 < k < 2^62`（`each_slice` の引数の範囲）と、`L` が繰り返しの上限より小さいこと。 -/
theorem hash_slice_inner_set_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k : Int) (c : Ctx)
    (st : St) (kf vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ g st', table isMs (kk + 8) "hash_slice_inner_set" [.ref "Hash" ha, .int k] c st =
      (.ok (.ref "Hash" g), st') ∧
      hashGet st'.heap g = some (sliceInner kf vf es.length k.toNat (sliceLen es.length k.toNat), .nil, 0) ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel ⊢
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen L K = S := ⟨_, rfl⟩
  rw [hSd]
  have hal : ha < st.heap.length := hashGet_lt_length hh
  have hb : ∃ ga S2, denote (table isMs (kk + 7)) HashSliceConsInnerSet.«hash_slice_inner_set».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.ref "Hash" ga), S2) ∧ hashGet S2.heap ga = some (sliceInner kf vf L K S, .nil, 0) ∧ S2.out = st.out := by
    rw [HashSliceConsInnerSet.Code.«hash_slice_inner_set_eq»]
    simp -implicitDefEqProofs only [HashSliceConsInnerSet.Code.«hash_slice_inner_set», RubyM.bind_run]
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
    have hga0 : hashGet H4 ga = some (sliceInner kf vf L K 0, .nil, 0) := by simp [H4, ga, hashGet, sliceInner]
    let J : Nat → St → Prop := fun i s =>
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧ hashGet s.heap ga = some (sliceInner kf vf L K i, .nil, 0)
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_slice_stopsET (W := (· = ga)) (k := kk + 4) (a := ha) (h := H4)
      (isMs_nodef _ (by simp)) hK hK' (by rw [hL]; exact hfuel) (by simp -implicitDefEqProofs only [ga]; omega)
      (fun j hj => by simp -implicitDefEqProofs only [H4, ga, List.length_append, List.length_singleton] at hj ⊢; omega)
      (hashGet_append_left hh)
      Y { env := E0, out := st.out, heap := H4, frames := E0 :: st.frames } J (fun _ _ => False) trivial
      (HeapUpd.refl _ _) (fun i s e h => h)
      (fun i s t h hT => ⟨h.1, h.2.1, HeapUpd.hashGet_of_not hT (by simp -implicitDefEqProofs only [ga]; omega) h.2.2⟩)
      (fun _ _ _ h _ _ => h) ⟨rfl, rfl, hga0⟩
      (by
        intro i hil s v ⟨ho, hfr, hgs⟩ _ hR
        rw [hL, hSd] at hil
        obtain ⟨q, ps, rfl, hqL, hqg, hpl, hp⟩ := hR
        rw [hL] at hpl
        have hqga : q ≠ ga := by simp -implicitDefEqProofs only [H4, List.length_append, List.length_singleton] at hqL; omega
        have hps : ∀ t (ht : t < ps.length), ∃ p, ps[t] = .ref "Array" p ∧ p ≠ ga ∧
            arrGet s.heap p = some [.int (kf (i * K + t)), .int (vf (i * K + t))] :=
          fun t ht => assocR_kv_g hkey hv (by simp [H4, ga]) (hp t ht)
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E0.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        simp -implicitDefEqProofs only [hbind]
        have hlw : (E0.set "w" (.ref "Array" q)).lookup "w" = .ref "Array" q := Env.lookup_set_self _ _ _
        obtain ⟨v1, hw1⟩ := win_set_kv (call := table isMs (kk + 7)) (c := c) (E0 := E0) (F := st.frames)
          (out := s.out) (a := i * K) (fk := fun x _ => x) (fv := fun _ y => y)
          (ke := do dispatch (table isMs (kk + 7)) (← var "kv") "[]" [← lit 0])
          (ge := do dispatch (table isMs (kk + 7)) (← var "kv") "[]" [← lit 1])
          (fun _ _ _ _ hl hp => kv_get0 hl hp) (fun _ _ _ _ hl hp => kv_get1 hl hp) hqg hps hgs hqga
          (by simp [E0, Env.lookup, List.lookup]) (by simp [E0]) (by rw [hpl]; omega)
        simp -implicitDefEqProofs only [bind_assoc] at hw1 ⊢
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hlw, bindO_ok]
        erw [hw1]
        simp -implicitDefEqProofs only [retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ga)) rfl _, ho, ?_, ?_⟩
        · show restoreVars E0 ["w"] (E0.set "w" (.ref "Array" q)) :: st.frames = E0 :: st.frames
          rw [restore_set_of_none (by simp [E0, List.lookup])]
        · rw [hashGet_set_same (hashGet_lt_length hgs), sliceInner_succ, ← hpl])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, -, ho, hfr, hgs⟩ | ⟨e, rfl, hf⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H4, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨ga, { s' with env := E0, frames := st.frames }, ?_, hgs, ho⟩
      simp [bindO, E0, Env.lookup, List.lookup]
    · exact hf.elim
  obtain ⟨ga, S2, hb, hga, ho⟩ := hb
  exact ⟨ga, _, table_call (m := HashSliceConsInnerSet.«hash_slice_inner_set») rfl rfl hb, hga, ho⟩

/-- **`hash_cons_inner_set` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）のキーが整数 `kf j`、値が整数 `vf j` のとき、
`hash_cons_inner_set(h, k)` は新しい Hash を返し、その組は、`L + 1 - k` 個の窓（`j` 番目から `k` 個の組）のそれぞれで、
前から値が 0 以上で続く組の値からキーへの対応を、前の窓から順に書いたもの（`consInner`）、既定値は nil。出力は変えない。
前提は、`0 < k < 2^62`（`each_cons` の引数の範囲）と、`L` が繰り返しの上限より小さいこと。 -/
theorem hash_cons_inner_set_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k : Int) (c : Ctx)
    (st : St) (kf vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ g st', table isMs (kk + 8) "hash_cons_inner_set" [.ref "Hash" ha, .int k] c st =
      (.ok (.ref "Hash" g), st') ∧
      hashGet st'.heap g = some (consInner kf vf k.toNat (es.length + 1 - k.toNat), .nil, 0) ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel ⊢
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  rw [hSd]
  have hal : ha < st.heap.length := hashGet_lt_length hh
  have hb : ∃ ga S2, denote (table isMs (kk + 7)) HashSliceConsInnerSet.«hash_cons_inner_set».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.ref "Hash" ga), S2) ∧ hashGet S2.heap ga = some (consInner kf vf K S, .nil, 0) ∧ S2.out = st.out := by
    rw [HashSliceConsInnerSet.Code.«hash_cons_inner_set_eq»]
    simp -implicitDefEqProofs only [HashSliceConsInnerSet.Code.«hash_cons_inner_set», RubyM.bind_run]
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
    have hga0 : hashGet H4 ga = some (consInner kf vf K 0, .nil, 0) := by simp [H4, ga, hashGet, consInner]
    let J : Nat → St → Prop := fun i s =>
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧ hashGet s.heap ga = some (consInner kf vf K i, .nil, 0)
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_cons_stopsET (W := (· = ga)) (k := kk + 4) (a := ha) (h := H4)
      (isMs_nodef _ (by simp)) hK hK' (by rw [hL]; exact hfuel) (by simp -implicitDefEqProofs only [ga]; omega)
      (fun j hj => by simp -implicitDefEqProofs only [H4, ga, List.length_append, List.length_singleton] at hj ⊢; omega)
      (hashGet_append_left hh)
      Y { env := E0, out := st.out, heap := H4, frames := E0 :: st.frames } J (fun _ _ => False) trivial
      (HeapUpd.refl _ _) (fun i s e h => h)
      (fun i s t h hT => ⟨h.1, h.2.1, HeapUpd.hashGet_of_not hT (by simp -implicitDefEqProofs only [ga]; omega) h.2.2⟩)
      (fun _ _ _ h _ _ => h) ⟨rfl, rfl, hga0⟩
      (by
        intro i hil s v ⟨ho, hfr, hgs⟩ _ hR
        rw [hL, hSd] at hil
        obtain ⟨q, ps, rfl, hqL, hqg, hpl, hp⟩ := hR
        have hqga : q ≠ ga := by simp -implicitDefEqProofs only [H4, List.length_append, List.length_singleton] at hqL; omega
        have hps : ∀ t (ht : t < ps.length), ∃ p, ps[t] = .ref "Array" p ∧ p ≠ ga ∧
            arrGet s.heap p = some [.int (kf (i + t)), .int (vf (i + t))] :=
          fun t ht => assocR_kv_g hkey hv (by simp [H4, ga]) (hp t ht)
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E0.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        simp -implicitDefEqProofs only [hbind]
        have hlw : (E0.set "w" (.ref "Array" q)).lookup "w" = .ref "Array" q := Env.lookup_set_self _ _ _
        obtain ⟨v1, hw1⟩ := win_set_kv (call := table isMs (kk + 7)) (c := c) (E0 := E0) (F := st.frames)
          (out := s.out) (a := i) (fk := fun _ y => y) (fv := fun x _ => x)
          (ke := do dispatch (table isMs (kk + 7)) (← var "kv") "[]" [← lit 1])
          (ge := do dispatch (table isMs (kk + 7)) (← var "kv") "[]" [← lit 0])
          (fun _ _ _ _ hl hp => kv_get1 hl hp) (fun _ _ _ _ hl hp => kv_get0 hl hp) hqg hps hgs hqga
          (by simp [E0, Env.lookup, List.lookup]) (by simp [E0]) (by rw [hpl]; omega)
        simp -implicitDefEqProofs only [bind_assoc] at hw1 ⊢
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hlw, bindO_ok]
        erw [hw1]
        simp -implicitDefEqProofs only [retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ga)) rfl _, ho, ?_, ?_⟩
        · show restoreVars E0 ["w"] (E0.set "w" (.ref "Array" q)) :: st.frames = E0 :: st.frames
          rw [restore_set_of_none (by simp [E0, List.lookup])]
        · rw [hashGet_set_same (hashGet_lt_length hgs), consInner_succ, hpl])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, -, ho, hfr, hgs⟩ | ⟨e, rfl, hf⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H4, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨ga, { s' with env := E0, frames := st.frames }, ?_, hgs, ho⟩
      simp [bindO, E0, Env.lookup, List.lookup]
    · exact hf.elim
  obtain ⟨ga, S2, hb, hga, ho⟩ := hb
  exact ⟨ga, _, table_call (m := HashSliceConsInnerSet.«hash_cons_inner_set») rfl rfl hb, hga, ho⟩

end SpinelSem.Specs.HashSliceConsInnerSet
