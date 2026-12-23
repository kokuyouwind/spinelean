import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceBreakVal
import SpinelSem.HashSliceConsDirectLemmas
import SpinelSem.HashSliceConsWiRevLemmas
import SpinelSem.ExcLemmas

/-!
# tests/programs/hash_slice_break_val.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceBreakVal.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceBreakVal.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceBreakVal.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceBreakVal

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_break_val.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceBreakVal.program =
      { stdout := "30\n6\n0\n4004\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_slice_break_val.rb のメソッド表。 -/
def hbMs : Methods := [HashSliceBreakVal.«hash_slice_break_key»]

theorem hbMs_nodef : NoDef hbMs "Hash#each_slice&" := by
  refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Hash の区切りごとに、キーが値より大きい組の手前までの値と、その組のキーを足す

`hash_slice_break_key(h, k)` は `h.each_slice(k) { |s| x = s.each { |kv| break kv[0] if kv[0] > kv[1]; t += kv[1] };
t += x if x.is_a?(Integer) }`。外は `hash_each_slice_stopsET`、内は `pairs_each_add_until`（条件は組のキーと値の比較、`break` の値は
組のキー）。内の `each` は、回し切れば区切りの配列を、`break` したらキーを返すので、`is_a?(Integer)` で `break` したかを見分ける。
-/

/-- **`j` 番目の区切りで値を足す組の数**: 区切り（`j * K` 番目から `min K (L - j * K)` 個）の前から、キー `kf` が値 `vf` 以下で
続く組の数。 -/
def sliceKeyLeLen (kf vf : Nat → Int) (L K j : Nat) : Nat :=
  leadCount (fun x => decide (kf x ≤ vf x)) (j * K) (min K (L - j * K))

/-- **`j` 番目の区切りで足すもの**: 前からキーが値以下で続く組の値の和と、その次の組（あれば）のキー。 -/
def sliceBreakKeySum (kf vf : Nat → Int) (L K j : Nat) : Int :=
  rangeSum vf (j * K) (sliceKeyLeLen kf vf L K j) +
    if sliceKeyLeLen kf vf L K j < min K (L - j * K) then kf (j * K + sliceKeyLeLen kf vf L K j) else 0

/-- **`hash_slice_break_key` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）のキーが整数 `kf j`、値が整数 `vf j` のとき、
`hash_slice_break_key(h, k)` は、組を `k` 個ずつに区切った `S = sliceLen L k` 個の区切りのそれぞれで、前からキーが値以下で続く組の
値と、そのあとにキーが値より大きい組があればそのキーを足したもの（`sliceBreakKeySum`）の和を返す。出力は変えない。前提は、
`0 < k < 2^62`（`each_slice` の引数の範囲）、`L` が繰り返しの上限より小さいこと、途中の和が整数のモードに収まること。 -/
theorem hash_slice_break_key_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k : Int) (c : Ctx)
    (st : St) (kf vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ i u : Nat, i < sliceLen es.length k.toNat → u ≤ sliceKeyLeLen kf vf es.length k.toNat i →
      Fits c.mode (rangeSum (sliceBreakKeySum kf vf es.length k.toNat) 0 i + rangeSum vf (i * k.toNat) u))
    (hfit' : ∀ i : Nat, i < sliceLen es.length k.toNat →
      Fits c.mode (rangeSum (sliceBreakKeySum kf vf es.length k.toNat) 0 (i + 1))) :
    ∃ st', table hbMs (kk + 8) "hash_slice_break_key" [.ref "Hash" ha, .int k] c st =
      (.ok (.int (rangeSum (sliceBreakKeySum kf vf es.length k.toNat) 0 (sliceLen es.length k.toNat))), st') ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast] at hfit hfit' ⊢
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit hfit' ⊢
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen L K = S := ⟨_, rfl⟩
  have hSiff : ∀ j, j < S ↔ j * K < L := fun j => by rw [← hSd]; exact lt_sliceLen_iff hK
  rw [hSd] at hfit hfit' ⊢
  let F : Nat → Int := sliceBreakKeySum kf vf L K
  have hb : ∃ S2, denote (table hbMs (kk + 7)) HashSliceBreakVal.«hash_slice_break_key».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.int (rangeSum F 0 S)), S2) ∧ S2.out = st.out := by
    rw [HashSliceBreakVal.Code.«hash_slice_break_key_eq»]
    let Et : Nat → Env := fun j => [("t", .int (rangeSum F 0 j)), ("h", Value.ref "Hash" ha), ("k", Value.int K)]
    simp only [HashSliceBreakVal.Code.«hash_slice_break_key», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("h", Value.ref "Hash" ha), ("k", Value.int K)] : Env) "t" (Value.int 0) = Et 0 := by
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
      hbMs_nodef hK hK' (by rw [hL]; exact hfuel) id (fun _ _ h => h) hh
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
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams (Et i) ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, hls, bindO_ok]
        obtain ⟨hlead, hnext⟩ := leadCount_spec (fun x => decide (kf x ≤ vf x)) (i * K) (min K (L - i * K))
        have hu0 : sliceKeyLeLen kf vf L K i ≤ ps.length := by rw [hpl]; exact leadCount_le _ _ _
        let call := table hbMs (kk + 7)
        let cbK : RubyM Value := do
          if (← binop .gt (← dispatch call (← var "kv") "[]" [← lit 0]) (← dispatch call (← var "kv") "[]" [← lit 1])).truthy
          then breakM (← dispatch call (← var "kv") "[]" [← lit 0]) else pure .nil
        have heval : ∀ t (ht : t < ps.length),
            cbK c (untilSt Ex (rangeSum F 0 i) vf (i * K) t ps[t] s.out s.heap st.frames) =
            if kf (i * K + t) > vf (i * K + t) then
              (.error (.brk (.int (kf (i * K + t)))), untilSt Ex (rangeSum F 0 i) vf (i * K) t ps[t] s.out s.heap st.frames)
            else (.ok .nil, untilSt Ex (rangeSum F 0 i) vf (i * K) t ps[t] s.out s.heap st.frames) := by
          intro t ht
          obtain ⟨p, hpt, hjt, hpg⟩ := hps t ht
          have hkp : ((sumEnv Ex (rangeSum F 0 i) vf (i * K) t).set "kv" (.ref "Array" p)).lookup "kv" = .ref "Array" p :=
            Env.lookup_set_self _ _ _
          simp only [cbK, untilSt, hpt, RubyM.bind_run, var_run, hkp, bindO_ok, lit_run (fits_zero' c.mode),
            lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1), dispatch_array]
          rw [arr_index_run (by rfl) hpg, arrIndex_pair_zero, hkey _ hjt]
          simp only [bindO_ok, hkp, dispatch_array]
          rw [arr_index_run (by rfl) hpg, arrIndex_pair_one, hv _ hjt]
          simp only [bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
          simp only [liftE, bindO_ok]
          by_cases hg : kf (i * K + t) > vf (i * K + t)
          · simp only [hg, decide_true, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, hkp, bindO_ok,
              lit_run (fits_zero' c.mode), dispatch_array]
            rw [arr_index_run (by rfl) hpg, arrIndex_pair_zero, hkey _ hjt]
            simp [breakM_run]
          · simp [hg, Value.truthy]
        obtain ⟨vin, hin, hvA, hvK⟩ := pairs_each_add_until (call := call) (c := c) (H := s.heap) (out := s.out)
          (frames := st.frames) (sel := 1) (E := Ex) (base := rangeSum F 0 i) (f := vf) (a := i * K)
          (u0 := sliceKeyLeLen kf vf L K i) (cb := cbK) (w := .int (kf (i * K + sliceKeyLeLen kf vf L K i))) hqg
          (fun t ht => by
            obtain ⟨p, hpt, hjt, hpg'⟩ := hps t ht
            exact ⟨p, _, hpt, hpg', by rw [arrIndex_pair_one, hv _ hjt]⟩)
          hu0
          (fun t ht hlt => ⟨.nil, by
            rw [heval t ht]
            have := hlead t hlt
            simp only [decide_eq_true_eq] at this
            simp [show ¬ kf (i * K + t) > vf (i * K + t) by omega]⟩)
          (fun h => by
            rw [heval _ h]
            have := hnext (by rw [hpl] at h; exact h)
            simp only [decide_eq_false_iff_not, Int.not_le] at this
            simp [sliceKeyLeLen, this])
          (fits_of_or (.inr ⟨by decide, by decide⟩)) hlt (by simp [Ex, Et, Env.set])
          (fun u hu => hfit i u hil hu) (by rw [hpl]; omega)
        simp only [cbK, bind_assoc, RubyM.ite_bind, blockM] at hin
        simp only [bind_assoc]
        rw [hin]
        have hE1t : (sumEnv Ex (rangeSum F 0 i) vf (i * K) (sliceKeyLeLen kf vf L K i)).lookup "t" =
            .int (rangeSum F 0 i + rangeSum vf (i * K) (sliceKeyLeLen kf vf L K i)) := sumEnv_lookup_t hlt _ _ _
        have hlen : ps.length = min K (L - i * K) := hpl
        simp only [bindO_ok, assign_run, isAM_run, Env.lookup_set_self]
        by_cases hbr : sliceKeyLeLen kf vf L K i < ps.length
        · have hvin := hvK hbr
          subst hvin
          have hFi : F i = rangeSum vf (i * K) (sliceKeyLeLen kf vf L K i) + kf (i * K + sliceKeyLeLen kf vf L K i) := by
            simp only [F, sliceBreakKeySum, show sliceKeyLeLen kf vf L K i < min K (L - i * K) by omega, ↓reduceIte]
          have hF : rangeSum F 0 (i + 1) =
              rangeSum F 0 i + rangeSum vf (i * K) (sliceKeyLeLen kf vf L K i) + kf (i * K + sliceKeyLeLen kf vf L K i) := by
            rw [rangeSum_succ, Nat.zero_add, hFi, Int.add_assoc]
          have hadd := hfit' i hil
          rw [hF] at hadd
          have hx : isAVH s.heap (.int (kf (i * K + sliceKeyLeLen kf vf L K i))) "Integer" = true := rfl
          simp only [hx, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, Env.lookup_set_of_ne _ _ (show "t" ≠ "x" by decide),
            hE1t, bindO_ok, Env.lookup_set_self]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hadd]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_⟩
          show restoreVars (Et i) ["s", "x"] _ :: st.frames = Et (i + 1) :: st.frames
          by_cases h0 : sliceKeyLeLen kf vf L K i = 0
          · simp [sumEnv, h0, restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hF, rangeSum_zero]
          · simp [sumEnv, h0, restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hF]
        · have hvin := hvA (by omega)
          subst hvin
          have hFi : F i = rangeSum vf (i * K) (sliceKeyLeLen kf vf L K i) := by
            simp only [F, sliceBreakKeySum, show ¬ sliceKeyLeLen kf vf L K i < min K (L - i * K) by omega, ↓reduceIte,
              Int.add_zero]
          have hF : rangeSum F 0 (i + 1) = rangeSum F 0 i + rangeSum vf (i * K) (sliceKeyLeLen kf vf L K i) := by
            rw [rangeSum_succ, Nat.zero_add, hFi]
          have hx : isAVH s.heap (.ref "Array" q) "Integer" = false := rfl
          simp only [hx, Value.truthy, Bool.false_eq_true, ↓reduceIte, RubyM.pure_run, retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_⟩
          show restoreVars (Et i) ["s", "x"] _ :: st.frames = Et (i + 1) :: st.frames
          by_cases h0 : sliceKeyLeLen kf vf L K i = 0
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
  exact ⟨_, table_call (m := HashSliceBreakVal.«hash_slice_break_key») rfl rfl hb, ho⟩

end SpinelSem.Specs.HashSliceBreakVal
