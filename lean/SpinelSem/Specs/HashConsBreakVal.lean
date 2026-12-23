import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashConsBreakVal
import SpinelSem.HashSliceConsDirectLemmas
import SpinelSem.HashSliceConsWiRevLemmas
import SpinelSem.ExcLemmas

/-!
# tests/programs/hash_cons_break_val.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashConsBreakVal.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashConsBreakVal.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashConsBreakVal.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashConsBreakVal

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_cons_break_val.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashConsBreakVal.program =
      { stdout := "-20\n0\n0\n-590\n-6\n0\n42\n138\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_cons_break_val.rb のメソッド表。 -/
def hcMs : Methods := [HashConsBreakVal.«hash_cons_break_neg», HashConsBreakVal.«hash_cons_break_prod»]

theorem hcMs_nodef : NoDef hcMs "Hash#each_cons&" := by
  refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Hash の窓ごとに、値が負の組の手前までのキーと、その組の値を足す

`hash_cons_break_neg(h, k)` は `h.each_cons(k) { |w| x = w.each { |kv| break kv[1] if kv[1] < 0; t += kv[0] };
t += x if x.is_a?(Integer) }`。外は `hash_each_cons_stopsET`、内は `pairs_each_add_until`（条件は組の値と 0 の比較、`break` の値は
組の値、足すのは組のキー）。`each_slice` の版（`Specs.HashSliceBreakVal`）と同じ形で、窓は `j` 番目から `k` 個の組。
-/

/-- **`j` 番目の窓でキーを足す組の数**: 窓（`j` 番目から `K` 個）の前から、値 `vf` が 0 以上で続く組の数。 -/
def consNonnegLen (vf : Nat → Int) (K j : Nat) : Nat :=
  leadCount (fun x => decide (0 ≤ vf x)) j K

/-- **`j` 番目の窓で足すもの**: 前から値が 0 以上で続く組のキーの和と、その次の組（あれば）の値。 -/
def consBreakNegSum (kf vf : Nat → Int) (K j : Nat) : Int :=
  rangeSum kf j (consNonnegLen vf K j) +
    if consNonnegLen vf K j < K then vf (j + consNonnegLen vf K j) else 0

/-- **`hash_cons_break_neg` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）のキーが整数 `kf j`、値が整数 `vf j` のとき、
`hash_cons_break_neg(h, k)` は、`S = L + 1 - k` 個の窓（`j` 番目から `k` 個の組）のそれぞれで、前から値が 0 以上で続く組の
キーと、そのあとに値が負の組があればその値を足したもの（`consBreakNegSum`）の和を返す。出力は変えない。前提は、
`0 < k < 2^62`（`each_cons` の引数の範囲）、`L` が繰り返しの上限より小さいこと、途中の和が整数のモードに収まること。 -/
theorem hash_cons_break_neg_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k : Int) (c : Ctx)
    (st : St) (kf vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ i u : Nat, i < es.length + 1 - k.toNat → u ≤ consNonnegLen vf k.toNat i →
      Fits c.mode (rangeSum (consBreakNegSum kf vf k.toNat) 0 i + rangeSum kf i u))
    (hfit' : ∀ i : Nat, i < es.length + 1 - k.toNat →
      Fits c.mode (rangeSum (consBreakNegSum kf vf k.toNat) 0 (i + 1))) :
    ∃ st', table hcMs (kk + 8) "hash_cons_break_neg" [.ref "Hash" ha, .int k] c st =
      (.ok (.int (rangeSum (consBreakNegSum kf vf k.toNat) 0 (es.length + 1 - k.toNat))), st') ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast] at hfit hfit' ⊢
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit hfit' ⊢
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  rw [hSd] at hfit hfit' ⊢
  let F : Nat → Int := consBreakNegSum kf vf K
  have hb : ∃ S2, denote (table hcMs (kk + 7)) HashConsBreakVal.«hash_cons_break_neg».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.int (rangeSum F 0 S)), S2) ∧ S2.out = st.out := by
    rw [HashConsBreakVal.Code.«hash_cons_break_neg_eq»]
    let Et : Nat → Env := fun j => [("t", .int (rangeSum F 0 j)), ("h", Value.ref "Hash" ha), ("k", Value.int K)]
    simp only [HashConsBreakVal.Code.«hash_cons_break_neg», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("h", Value.ref "Hash" ha), ("k", Value.int K)] : Env) "t" (Value.int 0) = Et 0 := by
      simp [Et, Env.set, rangeSum_zero]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    have hlh : (Et 0).lookup "h" = .ref "Hash" ha := by simp [Et, Env.lookup, List.lookup]
    have hlk : (Et 0).lookup "k" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp only [hlh, hlk]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_cons") = "Hash#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = Et i :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_cons_stopsET (W := fun _ => False) (k := kk + 4) (a := ha) (h := st.heap)
      hcMs_nodef hK hK' (by rw [hL]; exact hfuel) id (fun _ _ h => h) hh
      Y { env := Et 0, out := st.out, heap := st.heap, frames := Et 0 :: st.frames } J (fun _ _ => False) trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h _ => h) (fun _ _ _ h _ _ => h) ⟨rfl, rfl⟩
      (by
        intro i hil s v ⟨ho, hfr⟩ _ hR
        rw [hL, hSd] at hil
        obtain ⟨q, ps, rfl, hqg, hpl, hps⟩ := assocConsR_get hR
        let Ex : Env := (Et i).set "w" (.ref "Array" q)
        have hlt : Ex.lookup "t" = .int (rangeSum F 0 i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlw : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams (Et i) ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, hlw, bindO_ok]
        obtain ⟨hlead, hnext⟩ := leadCount_spec (fun x => decide (0 ≤ vf x)) i K
        have hu0 : consNonnegLen vf K i ≤ ps.length := by rw [hpl]; exact leadCount_le _ _ _
        let call := table hcMs (kk + 7)
        let cbK : RubyM Value := do
          if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy
          then breakM (← dispatch call (← var "kv") "[]" [← lit 1]) else pure .nil
        have heval : ∀ t (ht : t < ps.length),
            cbK c (untilSt Ex (rangeSum F 0 i) kf i t ps[t] s.out s.heap st.frames) =
            if vf (i + t) < 0 then
              (.error (.brk (.int (vf (i + t)))), untilSt Ex (rangeSum F 0 i) kf i t ps[t] s.out s.heap st.frames)
            else (.ok .nil, untilSt Ex (rangeSum F 0 i) kf i t ps[t] s.out s.heap st.frames) := by
          intro t ht
          obtain ⟨p, hpt, hjt, hpg⟩ := hps t ht
          have hkp : ((sumEnv Ex (rangeSum F 0 i) kf i t).set "kv" (.ref "Array" p)).lookup "kv" = .ref "Array" p :=
            Env.lookup_set_self _ _ _
          simp only [cbK, untilSt, hpt, RubyM.bind_run, var_run, hkp, bindO_ok,
            lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1), dispatch_array]
          rw [arr_index_run (by rfl) hpg, arrIndex_pair_one, hv _ hjt]
          simp only [bindO_ok, lit_run (fits_zero' c.mode)]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
          simp only [liftE, bindO_ok]
          by_cases hg : vf (i + t) < 0
          · simp only [hg, decide_true, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, hkp, bindO_ok,
              lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1), dispatch_array]
            rw [arr_index_run (by rfl) hpg, arrIndex_pair_one, hv _ hjt]
            simp [breakM_run]
          · simp [hg, Value.truthy]
        obtain ⟨vin, hin, hvA, hvK⟩ := pairs_each_add_until (call := call) (c := c) (H := s.heap) (out := s.out)
          (frames := st.frames) (sel := 0) (E := Ex) (base := rangeSum F 0 i) (f := kf) (a := i)
          (u0 := consNonnegLen vf K i) (cb := cbK) (w := .int (vf (i + consNonnegLen vf K i))) hqg
          (fun t ht => by
            obtain ⟨p, hpt, hjt, hpg'⟩ := hps t ht
            exact ⟨p, _, hpt, hpg', by rw [arrIndex_pair_zero, hkey _ hjt]⟩)
          hu0
          (fun t ht hlt => ⟨.nil, by
            rw [heval t ht]
            have := hlead t hlt
            simp only [decide_eq_true_eq] at this
            simp [show ¬ vf (i + t) < 0 by omega]⟩)
          (fun h => by
            rw [heval _ h]
            have := hnext (by rw [hpl] at h; exact h)
            simp only [decide_eq_false_iff_not, Int.not_le] at this
            simp [consNonnegLen, this])
          (fits_zero' c.mode) hlt (by simp [Ex, Et, Env.set])
          (fun u hu => hfit i u hil hu) (by rw [hpl]; omega)
        simp only [cbK, bind_assoc, RubyM.ite_bind, blockM] at hin
        simp only [bind_assoc]
        rw [hin]
        have hE1t : (sumEnv Ex (rangeSum F 0 i) kf i (consNonnegLen vf K i)).lookup "t" =
            .int (rangeSum F 0 i + rangeSum kf i (consNonnegLen vf K i)) := sumEnv_lookup_t hlt _ _ _
        simp only [bindO_ok, assign_run, isAM_run, Env.lookup_set_self]
        by_cases hbr : consNonnegLen vf K i < ps.length
        · have hvin := hvK hbr
          subst hvin
          have hFi : F i = rangeSum kf i (consNonnegLen vf K i) + vf (i + consNonnegLen vf K i) := by
            simp only [F, consBreakNegSum, show consNonnegLen vf K i < K by omega, ↓reduceIte]
          have hF : rangeSum F 0 (i + 1) =
              rangeSum F 0 i + rangeSum kf i (consNonnegLen vf K i) + vf (i + consNonnegLen vf K i) := by
            rw [rangeSum_succ, Nat.zero_add, hFi, Int.add_assoc]
          have hadd := hfit' i hil
          rw [hF] at hadd
          have hx : isAVH s.heap (.int (vf (i + consNonnegLen vf K i))) "Integer" = true := rfl
          simp only [hx, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, Env.lookup_set_of_ne _ _ (show "t" ≠ "x" by decide),
            hE1t, bindO_ok, Env.lookup_set_self]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hadd]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_⟩
          show restoreVars (Et i) ["w", "x"] _ :: st.frames = Et (i + 1) :: st.frames
          by_cases h0 : consNonnegLen vf K i = 0
          · simp [sumEnv, h0, restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hF, rangeSum_zero]
          · simp [sumEnv, h0, restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hF]
        · have hvin := hvA (by omega)
          subst hvin
          have hFi : F i = rangeSum kf i (consNonnegLen vf K i) := by
            simp only [F, consBreakNegSum, show ¬ consNonnegLen vf K i < K by omega, ↓reduceIte, Int.add_zero]
          have hF : rangeSum F 0 (i + 1) = rangeSum F 0 i + rangeSum kf i (consNonnegLen vf K i) := by
            rw [rangeSum_succ, Nat.zero_add, hFi]
          have hx : isAVH s.heap (.ref "Array" q) "Integer" = false := rfl
          simp only [hx, Value.truthy, Bool.false_eq_true, ↓reduceIte, RubyM.pure_run, retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_⟩
          show restoreVars (Et i) ["w", "x"] _ :: st.frames = Et (i + 1) :: st.frames
          by_cases h0 : consNonnegLen vf K i = 0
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
  exact ⟨_, table_call (m := HashConsBreakVal.«hash_cons_break_neg») rfl rfl hb, ho⟩

/-!
### Hash の窓ごとに、キーと値が等しい組の手前までの積と、その組のキーを足す

`hash_cons_break_prod(h, k)` は `h.each_cons(k) { |w| x = w.each { |kv| break kv[0] if kv[0] == kv[1]; t += kv[0] * kv[1] };
t += x if x.is_a?(Integer) }`。内は足す式も一般の式にした `pairs_each_add_untilG`（足す式は `kv[0] * kv[1]`）。
-/

/-- **`j` 番目の窓で積を足す組の数**: 窓（`j` 番目から `K` 個）の前から、キー `kf` と値 `vf` が異なる組が続く数。 -/
def consNeLen (kf vf : Nat → Int) (K j : Nat) : Nat :=
  leadCount (fun x => decide (kf x ≠ vf x)) j K

/-- **`j` 番目の窓で足すもの**: 前からキーと値が異なる組が続くあいだのキーと値の積の和と、その次の組（あれば）のキー。 -/
def consBreakEqSum (kf vf : Nat → Int) (K j : Nat) : Int :=
  rangeSum (fun x => kf x * vf x) j (consNeLen kf vf K j) +
    if consNeLen kf vf K j < K then kf (j + consNeLen kf vf K j) else 0

/-- **`hash_cons_break_prod` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）のキーが整数 `kf j`、値が整数 `vf j` のとき、
`hash_cons_break_prod(h, k)` は、`S = L + 1 - k` 個の窓のそれぞれで、前からキーと値が異なる組が続くあいだのキーと値の積と、
そのあとにキーと値が等しい組があればそのキーを足したもの（`consBreakEqSum`）の和を返す。出力は変えない。前提は、
`0 < k < 2^62`、`L` が繰り返しの上限より小さいこと、組ごとの積と途中の和が整数のモードに収まること。 -/
theorem hash_cons_break_prod_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k : Int) (c : Ctx)
    (st : St) (kf vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hmul : ∀ j, j < es.length → Fits c.mode (kf j * vf j))
    (hfit : ∀ i u : Nat, i < es.length + 1 - k.toNat → u ≤ consNeLen kf vf k.toNat i →
      Fits c.mode (rangeSum (consBreakEqSum kf vf k.toNat) 0 i + rangeSum (fun x => kf x * vf x) i u))
    (hfit' : ∀ i : Nat, i < es.length + 1 - k.toNat →
      Fits c.mode (rangeSum (consBreakEqSum kf vf k.toNat) 0 (i + 1))) :
    ∃ st', table hcMs (kk + 8) "hash_cons_break_prod" [.ref "Hash" ha, .int k] c st =
      (.ok (.int (rangeSum (consBreakEqSum kf vf k.toNat) 0 (es.length + 1 - k.toNat))), st') ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast] at hfit hfit' ⊢
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit hfit' hmul ⊢
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  rw [hSd] at hfit hfit' ⊢
  let F : Nat → Int := consBreakEqSum kf vf K
  let P : Nat → Int := fun x => kf x * vf x
  have hb : ∃ S2, denote (table hcMs (kk + 7)) HashConsBreakVal.«hash_cons_break_prod».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.int (rangeSum F 0 S)), S2) ∧ S2.out = st.out := by
    rw [HashConsBreakVal.Code.«hash_cons_break_prod_eq»]
    let Et : Nat → Env := fun j => [("t", .int (rangeSum F 0 j)), ("h", Value.ref "Hash" ha), ("k", Value.int K)]
    simp only [HashConsBreakVal.Code.«hash_cons_break_prod», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("h", Value.ref "Hash" ha), ("k", Value.int K)] : Env) "t" (Value.int 0) = Et 0 := by
      simp [Et, Env.set, rangeSum_zero]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    have hlh : (Et 0).lookup "h" = .ref "Hash" ha := by simp [Et, Env.lookup, List.lookup]
    have hlk : (Et 0).lookup "k" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp only [hlh, hlk]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_cons") = "Hash#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = Et i :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_cons_stopsET (W := fun _ => False) (k := kk + 4) (a := ha) (h := st.heap)
      hcMs_nodef hK hK' (by rw [hL]; exact hfuel) id (fun _ _ h => h) hh
      Y { env := Et 0, out := st.out, heap := st.heap, frames := Et 0 :: st.frames } J (fun _ _ => False) trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h _ => h) (fun _ _ _ h _ _ => h) ⟨rfl, rfl⟩
      (by
        intro i hil s v ⟨ho, hfr⟩ _ hR
        rw [hL, hSd] at hil
        obtain ⟨q, ps, rfl, hqg, hpl, hps⟩ := assocConsR_get hR
        let Ex : Env := (Et i).set "w" (.ref "Array" q)
        have hlt : Ex.lookup "t" = .int (rangeSum F 0 i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlw : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams (Et i) ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, hlw, bindO_ok]
        obtain ⟨hlead, hnext⟩ := leadCount_spec (fun x => decide (kf x ≠ vf x)) i K
        have hu0 : consNeLen kf vf K i ≤ ps.length := by rw [hpl]; exact leadCount_le _ _ _
        let call := table hcMs (kk + 7)
        let cbK : RubyM Value := do
          if (← binop .eq (← dispatch call (← var "kv") "[]" [← lit 0]) (← dispatch call (← var "kv") "[]" [← lit 1])).truthy
          then breakM (← dispatch call (← var "kv") "[]" [← lit 0]) else pure .nil
        let geK : RubyM Value := do
          binop .mul (← dispatch call (← var "kv") "[]" [← lit 0]) (← dispatch call (← var "kv") "[]" [← lit 1])
        have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
        have heval : ∀ t (ht : t < ps.length),
            cbK c (untilSt Ex (rangeSum F 0 i) P i t ps[t] s.out s.heap st.frames) =
            if kf (i + t) = vf (i + t) then
              (.error (.brk (.int (kf (i + t)))), untilSt Ex (rangeSum F 0 i) P i t ps[t] s.out s.heap st.frames)
            else (.ok .nil, untilSt Ex (rangeSum F 0 i) P i t ps[t] s.out s.heap st.frames) := by
          intro t ht
          obtain ⟨p, hpt, hjt, hpg⟩ := hps t ht
          have hkp : ((sumEnv Ex (rangeSum F 0 i) P i t).set "kv" (.ref "Array" p)).lookup "kv" = .ref "Array" p :=
            Env.lookup_set_self _ _ _
          simp only [cbK, untilSt, hpt, RubyM.bind_run, var_run, hkp, bindO_ok, lit_run (fits_zero' c.mode),
            lit_run hone, dispatch_array]
          rw [arr_index_run (by rfl) hpg, arrIndex_pair_zero, hkey _ (by omega)]
          simp only [bindO_ok, hkp, dispatch_array]
          rw [arr_index_run (by rfl) hpg, arrIndex_pair_one, hv _ (by omega)]
          simp only [bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_eq]
          simp only [liftE, bindO_ok]
          by_cases hg : kf (i + t) = vf (i + t)
          · simp only [hg, decide_true, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, hkp, bindO_ok,
              lit_run (fits_zero' c.mode), dispatch_array]
            rw [arr_index_run (by rfl) hpg, arrIndex_pair_zero, hkey _ (by omega), hg]
            simp [breakM_run]
          · simp [hg, Value.truthy]
        have hge : ∀ t (ht : t < ps.length), t < consNeLen kf vf K i →
            geK c (untilSt Ex (rangeSum F 0 i) P i t ps[t] s.out s.heap st.frames) =
            (.ok (.int (P (i + t))), untilSt Ex (rangeSum F 0 i) P i t ps[t] s.out s.heap st.frames) := by
          intro t ht _
          obtain ⟨p, hpt, hjt, hpg⟩ := hps t ht
          have hkp : ((sumEnv Ex (rangeSum F 0 i) P i t).set "kv" (.ref "Array" p)).lookup "kv" = .ref "Array" p :=
            Env.lookup_set_self _ _ _
          simp only [geK, untilSt, hpt, RubyM.bind_run, var_run, hkp, bindO_ok, lit_run (fits_zero' c.mode),
            lit_run hone, dispatch_array]
          rw [arr_index_run (by rfl) hpg, arrIndex_pair_zero, hkey _ (by omega)]
          simp only [bindO_ok, hkp, dispatch_array]
          rw [arr_index_run (by rfl) hpg, arrIndex_pair_one, hv _ (by omega)]
          simp only [bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul (hmul _ (by omega))]
          rfl
        obtain ⟨vin, hin, hvA, hvK⟩ := pairs_each_add_untilG (call := call) (c := c) (H := s.heap) (out := s.out)
          (frames := st.frames) (E := Ex) (base := rangeSum F 0 i) (f := P) (a := i)
          (u0 := consNeLen kf vf K i) (cb := cbK) (ge := geK) (w := .int (kf (i + consNeLen kf vf K i))) hqg
          hu0
          (fun t ht hlt => ⟨.nil, by
            rw [heval t ht]
            have := hlead t hlt
            simp only [decide_eq_true_eq] at this
            simp [this]⟩)
          (fun h => by
            rw [heval _ h]
            have heq : kf (i + consNeLen kf vf K i) = vf (i + consNeLen kf vf K i) := by
              have := hnext (by rw [hpl] at h; exact h)
              simpa [consNeLen] using this
            simp [heq])
          hge hlt (by simp [Ex, Et, Env.set])
          (fun u hu => hfit i u hil hu) (by rw [hpl]; omega)
        simp only [cbK, geK, bind_assoc, RubyM.ite_bind, blockM] at hin
        simp only [bind_assoc]
        rw [hin]
        have hE1t : (sumEnv Ex (rangeSum F 0 i) P i (consNeLen kf vf K i)).lookup "t" =
            .int (rangeSum F 0 i + rangeSum P i (consNeLen kf vf K i)) := sumEnv_lookup_t hlt _ _ _
        simp only [bindO_ok, assign_run, isAM_run, Env.lookup_set_self]
        by_cases hbr : consNeLen kf vf K i < ps.length
        · have hvin := hvK hbr
          subst hvin
          have hFi : F i = rangeSum P i (consNeLen kf vf K i) + kf (i + consNeLen kf vf K i) := by
            simp only [F, P, consBreakEqSum, show consNeLen kf vf K i < K by omega, ↓reduceIte]
          have hF : rangeSum F 0 (i + 1) =
              rangeSum F 0 i + rangeSum P i (consNeLen kf vf K i) + kf (i + consNeLen kf vf K i) := by
            rw [rangeSum_succ, Nat.zero_add, hFi, Int.add_assoc]
          have hadd := hfit' i hil
          rw [hF] at hadd
          have hx : isAVH s.heap (.int (kf (i + consNeLen kf vf K i))) "Integer" = true := rfl
          simp only [hx, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, Env.lookup_set_of_ne _ _ (show "t" ≠ "x" by decide),
            hE1t, bindO_ok, Env.lookup_set_self]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hadd]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_⟩
          show restoreVars (Et i) ["w", "x"] _ :: st.frames = Et (i + 1) :: st.frames
          by_cases h0 : consNeLen kf vf K i = 0
          · simp [sumEnv, h0, restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hF, rangeSum_zero]
          · simp [sumEnv, h0, restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hF]
        · have hvin := hvA (by omega)
          subst hvin
          have hFi : F i = rangeSum P i (consNeLen kf vf K i) := by
            simp only [F, P, consBreakEqSum, show ¬ consNeLen kf vf K i < K by omega, ↓reduceIte, Int.add_zero]
          have hF : rangeSum F 0 (i + 1) = rangeSum F 0 i + rangeSum P i (consNeLen kf vf K i) := by
            rw [rangeSum_succ, Nat.zero_add, hFi]
          have hx : isAVH s.heap (.ref "Array" q) "Integer" = false := rfl
          simp only [hx, Value.truthy, Bool.false_eq_true, ↓reduceIte, RubyM.pure_run, retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_⟩
          show restoreVars (Et i) ["w", "x"] _ :: st.frames = Et (i + 1) :: st.frames
          by_cases h0 : consNeLen kf vf K i = 0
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
  exact ⟨_, table_call (m := HashConsBreakVal.«hash_cons_break_prod») rfl rfl hb, ho⟩

end SpinelSem.Specs.HashConsBreakVal
