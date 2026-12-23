import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceConsDirect
import SpinelSem.HashSliceConsDirectLemmas
import SpinelSem.HashSliceConsWiRevLemmas

/-!
# tests/programs/hash_slice_cons_direct.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceConsDirect.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceConsDirect.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceConsDirect.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceConsDirect

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_cons_direct.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceConsDirect.program =
      { stdout := "18\n0\n0\n4321\n12\n0\n0\n150\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_slice_cons_direct.rb のメソッド表。 -/
def hdMs : Methods := [HashSliceConsDirect.«hash_slice_vals_upto», HashSliceConsDirect.«hash_cons_keys_first»]

theorem hdMs_nodef (f : String) (hf : f ∈ ["Hash#each_slice&", "Hash#each_cons&"]) : NoDef hdMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Hash の区切りごとに、キーが上限を超える組の手前までの値を足す

`hash_slice_vals_upto(h, k, m)` は `h.each_slice(k) { |s| s.each { |kv| break if kv[0] > m; t += kv[1] } }`。外は
`hash_each_slice_stopsET`（`sendBlock_hash_enum` で Hash の `each_slice` の呼び出しにする）、内は `pairs_each_add_upto`（内の
`break` は内の `each` だけを抜ける）で、区切りごとに1歩で進める。
-/

/-- **`j` 番目の区切りで足す組の数**: 区切り（`j * K` 番目から `min K (L - j * K)` 個）の前から、キー `kf` が `m` 以下で続く組の数。 -/
def sliceUptoLen (kf : Nat → Int) (m : Int) (L K j : Nat) : Nat :=
  leadCount (fun x => decide (kf x ≤ m)) (j * K) (min K (L - j * K))

/-- **`j` 番目の区切りで足す値の和**。 -/
def sliceUptoSum (kf vf : Nat → Int) (m : Int) (L K j : Nat) : Int := rangeSum vf (j * K) (sliceUptoLen kf m L K j)

/-- **`hash_slice_vals_upto` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）のキーが整数 `kf j`、値が整数 `vf j` のとき、
`hash_slice_vals_upto(h, k, m)` は、組を `k` 個ずつに区切った `S = sliceLen L k` 個の区切りのそれぞれで、前からキーが `m` 以下で
続く組の値を足したもの（`sliceUptoSum`）の和を返す。出力は変えない。前提は、`0 < k < 2^62`（`each_slice` の引数の範囲）、`L` が
繰り返しの上限より小さいこと、途中の和（前の `i` 個の区切りの和に、`i + 1` 個目の区切りの前から `u` 個を足したもの）が整数の
モードに収まること。 -/
theorem hash_slice_vals_upto_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k m : Int) (c : Ctx)
    (st : St) (kf vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ i u : Nat, i < sliceLen es.length k.toNat → u ≤ sliceUptoLen kf m es.length k.toNat i →
      Fits c.mode (rangeSum (sliceUptoSum kf vf m es.length k.toNat) 0 i + rangeSum vf (i * k.toNat) u)) :
    ∃ st', table hdMs (kk + 8) "hash_slice_vals_upto" [.ref "Hash" ha, .int k, .int m] c st =
      (.ok (.int (rangeSum (sliceUptoSum kf vf m es.length k.toNat) 0 (sliceLen es.length k.toNat))), st') ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast] at hfit ⊢
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit ⊢
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen L K = S := ⟨_, rfl⟩
  have hSiff : ∀ j, j < S ↔ j * K < L := fun j => by rw [← hSd]; exact lt_sliceLen_iff hK
  rw [hSd] at hfit ⊢
  let F : Nat → Int := sliceUptoSum kf vf m L K
  have hb : ∃ S2, denote (table hdMs (kk + 7)) HashSliceConsDirect.«hash_slice_vals_upto».body c
        { st with env := ["h", "k", "m"].zip [Value.ref "Hash" ha, .int K, .int m] } =
        (.ok (.int (rangeSum F 0 S)), S2) ∧ S2.out = st.out := by
    rw [HashSliceConsDirect.Code.«hash_slice_vals_upto_eq»]
    let Et : Nat → Env := fun j =>
      [("t", .int (rangeSum F 0 j)), ("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)]
    simp only [HashSliceConsDirect.Code.«hash_slice_vals_upto», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)] : Env) "t"
        (Value.int 0) = Et 0 := by
      simp [Et, Env.set, rangeSum_zero]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    have hlh : (Et 0).lookup "h" = .ref "Hash" ha := by simp [Et, Env.lookup, List.lookup]
    have hlk : (Et 0).lookup "k" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp only [hlh, hlk]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_slice") = "Hash#each_slice" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = Et i :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_slice_stopsET (W := fun _ => False) (k := kk + 4) (a := ha) (h := st.heap)
      (hdMs_nodef _ (by simp)) hK hK' (by rw [hL]; exact hfuel) id (fun _ _ h => h) hh
      Y { env := Et 0, out := st.out, heap := st.heap, frames := Et 0 :: st.frames } J (fun _ _ => False) trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h _ => h) (fun _ _ _ h _ _ => h) ⟨rfl, rfl⟩
      (by
        intro i hil s v ⟨ho, hfr⟩ _ hR
        rw [hL, hSd] at hil
        have hjL : i * K < L := (hSiff _).1 hil
        obtain ⟨q, ps, rfl, hqg, hpl, hps⟩ := assocSliceR_get hR
        rw [hL] at hpl
        let Ex : Env := (Et i).set "s" (.ref "Array" q)
        have hlt : Ex.lookup "t" = .int (rangeSum F 0 i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams (Et i) ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, hls, bindO_ok]
        obtain ⟨hlead, hnext⟩ := leadCount_spec (fun x => decide (kf x ≤ m)) (i * K) (min K (L - i * K))
        have hu0 : sliceUptoLen kf m L K i ≤ ps.length := by
          rw [hpl]; exact leadCount_le _ _ _
        obtain ⟨vin, hin⟩ := pairs_each_add_upto (call := table hdMs (kk + 7)) (c := c) (H := s.heap) (out := s.out)
          (frames := st.frames) (bsel := 0) (sel := 1) (lim := m) (E := Ex) (base := rangeSum F 0 i) (g := kf) (f := vf) (a := i * K)
          (u0 := sliceUptoLen kf m L K i) hqg
          (fun t ht => by
            obtain ⟨p, hpt, hjt, hpg'⟩ := hps t ht
            exact ⟨p, _, hpt, hpg', by rw [arrIndex_pair_zero, hkey _ hjt], by rw [arrIndex_pair_one, hv _ hjt]⟩)
          hu0
          (fun t ht => by have := hlead t ht; simpa using this)
          (fun h => by
            rw [hpl] at h
            have := hnext h
            simp only [decide_eq_false_iff_not, Int.not_le] at this
            exact this)
          (fits_zero' c.mode) (fits_of_or (.inr ⟨by decide, by decide⟩)) hlt hlm (by simp [Ex, Et, Env.set])
          (fun u hu => hfit i u hil hu) (by rw [hpl]; omega)
        erw [hin]
        simp only [retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_⟩
        show restoreVars (Et i) ["s"] (sumEnv Ex (rangeSum F 0 i) vf (i * K) (sliceUptoLen kf m L K i)) :: st.frames =
          Et (i + 1) :: st.frames
        have hF : rangeSum F 0 (i + 1) = rangeSum F 0 i + rangeSum vf (i * K) (sliceUptoLen kf m L K i) := by
          simp [rangeSum_succ, F, sliceUptoSum]
        by_cases h0 : sliceUptoLen kf m L K i = 0
        · simp [sumEnv, h0, restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hF, rangeSum_zero]
        · simp [sumEnv, h0, restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hF])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, -, ho, hfr⟩ | ⟨e, rfl, hf⟩
    · have hcb := callBlockO_ok (st := ⟨Et 0, st.out, st.heap, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et S, frames := st.frames }, ?_, ho⟩
      simp [bindO, Et, Env.lookup, List.lookup]
    · exact hf.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := HashSliceConsDirect.«hash_slice_vals_upto») rfl rfl hb, ho⟩

/-!
### Hash の前から決まった数の窓の組のキーを全部足し、数えて外の `break` で抜ける

`hash_cons_keys_first(h, k, m)` は `h.each_cons(k) { |w| break if c >= m; c += 1; w.each { |kv| t += kv[0] } }`。外は
`hash_each_cons_stopsET`、内は `pairs_each_add`。外の `break` は `callBlockO_brkOut` が受け止める。ブロックで書く変数は `c`・`t` の
順に書くので、Ruby でも `c = 0` を `t = 0` の前に置き、環境の並びを毎回 `t`・`c` の順にそろえる。
-/

/-- **`hash_cons_keys_first` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）のキーがどれも整数 `kf j` のとき、
`hash_cons_keys_first(h, k, m)` は、`S = L + 1 - k` 個の窓のうち前から `min S m` 個（`m` が負なら 0 個）について、窓の組のキーを
全部足したもの（窓ごとの和 `rangeSum kf j k` の和）を返す。出力は変えない。前提は、`0 < k < 2^62`（`each_cons` の引数の範囲）、
`L` が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より小さいこと）、途中の和が整数のモードに収まること。 -/
theorem hash_cons_keys_first_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k m : Int) (c : Ctx)
    (st : St) (kf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62)
    (hfuel : es.length < c.fuel) (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807)
    (hfit : ∀ i u : Nat, i < es.length + 1 - k.toNat → u ≤ k.toNat →
      Fits c.mode (rangeSum (fun j => rangeSum kf j k.toNat) 0 i + rangeSum kf i u)) :
    ∃ st', table hdMs (kk + 8) "hash_cons_keys_first" [.ref "Hash" ha, .int k, .int m] c st =
      (.ok (.int (rangeSum (fun j => rangeSum kf j k.toNat) 0 (min (es.length + 1 - k.toNat) m.toNat))), st') ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast] at hfit ⊢
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hmode hfit ⊢
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  simp only [hSd] at hfit ⊢
  let G : Nat → Int := fun j => rangeSum kf j K
  let C := min S m.toNat
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L + 1 → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  have hb : ∃ S2, denote (table hdMs (kk + 7)) HashSliceConsDirect.«hash_cons_keys_first».body c
        { st with env := ["h", "k", "m"].zip [Value.ref "Hash" ha, .int K, .int m] } =
        (.ok (.int (rangeSum G 0 C)), S2) ∧ S2.out = st.out := by
    rw [HashSliceConsDirect.Code.«hash_cons_keys_first_eq»]
    let Et : Nat → Env := fun j =>
      [("t", .int (rangeSum G 0 j)), ("c", .int j), ("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)]
    simp only [HashSliceConsDirect.Code.«hash_cons_keys_first», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : (Env.set ([("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)] : Env) "c"
        (Value.int 0)).set "t" (Value.int 0) = Et 0 := by
      simp [Et, Env.set, rangeSum_zero]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    have hlh : (Et 0).lookup "h" = .ref "Hash" ha := by simp [Et, Env.lookup, List.lookup]
    have hlk : (Et 0).lookup "k" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp only [hlh, hlk]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_cons") = "Hash#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ C ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ C < S ∧
      s.out = st.out ∧ s.frames = Et C :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_cons_stopsET (W := fun _ => False) (k := kk + 4) (a := ha) (h := st.heap)
      (hdMs_nodef _ (by simp)) hK hK' (by rw [hL]; exact hfuel) id (fun _ _ h => h) hh
      Y { env := Et 0, out := st.out, heap := st.heap, frames := Et 0 :: st.frames } J Q trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h _ => h) (fun _ _ _ h _ _ => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiC, ho, hfr⟩ _ hR
        rw [hL, hSd] at hil
        obtain ⟨q, ps, rfl, hqg, hpl, hps⟩ := assocConsR_get hR
        let Ex : Env := (Et i).set "w" (.ref "Array" q)
        have hlw : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup]
        have hlc : Ex.lookup "c" = .int i := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams (Et i) ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlc, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp only [liftE, bindO_ok]
        by_cases hge : (i : Int) ≥ m
        · -- 数えた窓が m 個に達した: break で抜ける
          have hiC' : i = C := by simp only [C] at hiC ⊢; omega
          right; left
          simp only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run]
          refine ⟨_, _, _, rfl, by simp, fun _ => ⟨rfl, by simp only [C]; omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["w"] Ex :: st.frames = Et C :: st.frames
          rw [← hiC']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiC' : i + 1 ≤ C := by simp only [C] at hiC ⊢; omega
          have hc1 : Fits c.mode ((i : Int) + 1) := hfitL _ (by omega) (by omega)
          simp only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlc, lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1)]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hc1]
          simp only [liftE, bindO_ok, assign_run]
          let Ex2 : Env := Ex.set "c" (.int ((i : Int) + 1))
          have hlw2 : Ex2.lookup "w" = .ref "Array" q := by simp [Ex2, Ex, Et, Env.set, Env.lookup, List.lookup]
          have hlt2 : Ex2.lookup "t" = .int (rangeSum G 0 i) := by simp [Ex2, Ex, Et, Env.set, Env.lookup, List.lookup]
          simp only [show Ex.set "c" (.int ((i : Int) + 1)) = Ex2 from rfl, hlw2]
          have htv : rangeSum G 0 i + rangeSum kf i ps.length = rangeSum G 0 (i + 1) := by
            rw [rangeSum_succ, hpl]; simp only [G, Nat.zero_add]
          erw [pairs_each_add (E := Ex2) (base := rangeSum G 0 i) (f := kf) (a := i) hqg (by rw [hpl]; exact hK)
            (fun t ht => by
              obtain ⟨p, hpt, hjt, hpg'⟩ := hps t ht
              exact ⟨p, _, hpt, hpg', by rw [arrIndex_pair_zero, hkey _ hjt]⟩)
            (fits_zero' c.mode) hlt2 (by simp [Ex2, Ex, Et, Env.set])
            (fun u hu => hfit i u hil (by rw [← hpl]; exact hu))
            (by rw [hpl]; omega)]
          simp only [retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiC', ho, ?_⟩
          show restoreVars (Et i) ["w"] (Ex2.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex2, Ex, Et, Env.set, List.filter, List.lookup, htv])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, -, hSC, ho, hfr⟩ | ⟨e, rfl, rfl, hCS, ho, hfr⟩
    · -- 窓を回し切った
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, st.heap, st.frames⟩) hrun hfr
      erw [hcb]
      have hCS : C = S := by simp only [C] at hSC ⊢; omega
      refine ⟨{ s' with env := Et S, frames := st.frames }, ?_, ho⟩
      simp [bindO, Et, Env.lookup, List.lookup, hCS]
    · -- C 個目で break
      have hcb := callBlockO_brkOut (st := ⟨Et 0, st.out, st.heap, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et C, frames := st.frames }, ?_, ho⟩
      simp [bindO, Et, Env.lookup, List.lookup]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := HashSliceConsDirect.«hash_cons_keys_first») rfl rfl hb, ho⟩

end SpinelSem.Specs.HashSliceConsDirect
