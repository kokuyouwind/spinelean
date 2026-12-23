import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrConsBreakVal
import SpinelSem.HashSliceConsDirectLemmas
import SpinelSem.ArrConsEnumrLemmas
import SpinelSem.RangeSliceConsEnumrLemmas
import SpinelSem.ExcLemmas

/-!
# tests/programs/arr_cons_break_val.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrConsBreakVal.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrConsBreakVal.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrConsBreakVal.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrConsBreakVal

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/arr_cons_break_val.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrConsBreakVal.program =
      { stdout := "-23\n0\n0\n-72\n10\n28\n0\n-4\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- arr_cons_break_val.rb のメソッド表。 -/
def acMs : Methods := [ArrConsBreakVal.«arr_cons_break_neg», ArrConsBreakVal.«range_slice_break_neg»]

theorem acMs_nodef (f : String) (hf : f ∈ ["Array#each_cons&", "Range#each_slice&"]) : NoDef acMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 窓・区切りごとに、負の要素の手前までの要素と、その負の要素の2倍を足す

どちらのメソッドも、窓・区切り `w` を `w.each { |y| break y * 2 if y < 0; t += y }` で回し、`break` した値（整数）なら足す。
内は `elems_each_add_untilN`（`Specs.ArrSliceBreakVal` と同じ）。外は、配列の `each_cons` なら `arr_each_cons_stopsGEF`、
Range の `each_slice` なら `range_each_slice_stopsGEF`（どちらも Enumerable の Ruby の本体で回り、ブロックは frames に積まれる）。
-/

/-- **`a` 番目から `len` 個のうち、足す要素の数**: 前から 0 以上で続く要素の数。 -/
def leadNonneg (g : Nat → Int) (a len : Nat) : Nat :=
  leadCount (fun x => decide (0 ≤ g x)) a len

/-- **`a` 番目から `len` 個の窓・区切りで足すもの**: 前から 0 以上で続く要素の和と、その次の要素（あれば負）の2倍。 -/
def breakNegSum (g : Nat → Int) (a len : Nat) : Int :=
  rangeSum g a (leadNonneg g a len) + if leadNonneg g a len < len then g (a + leadNonneg g a len) * 2 else 0

/-- `j` 番目の窓（`j` 番目から `K` 個）で足すもの。 -/
def consNegSum (g : Nat → Int) (K j : Nat) : Int := breakNegSum g j K

/-- **`arr_cons_break_neg` の仕様**: 番地 `aa` の配列 `xs`（`L = xs.length`）の `j` 番目が整数 `g j` のとき、
`arr_cons_break_neg(a, k)` は、`L + 1 - k` 個の窓（`j` 番目から `k` 個）のそれぞれで、前から 0 以上で続く要素と、
そのあとに負の要素があればその2倍を足したもの（`consNegSum`）の和を返す。出力は変えない。前提は、`0 < k < 2^62`
（`each_cons` の引数の範囲）、`L` が繰り返しの上限より小さいこと、途中の和と負の要素の2倍が整数のモードに収まること。 -/
theorem arr_cons_break_neg_call (kk aa : Nat) (xs : List Value) (k : Int) (c : Ctx) (st : St) (g : Nat → Int)
    (ha : arrGet st.heap aa = some xs) (hx : ∀ j (hj : j < xs.length), xs[j] = .int (g j))
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : xs.length < c.fuel)
    (hfit : ∀ i u : Nat, i < xs.length + 1 - k.toNat → u ≤ leadNonneg g i k.toNat →
      Fits c.mode (rangeSum (consNegSum g k.toNat) 0 i + rangeSum g i u))
    (hfit2 : ∀ j, j < xs.length → Fits c.mode (g j * 2))
    (hfit' : ∀ i : Nat, i < xs.length + 1 - k.toNat →
      Fits c.mode (rangeSum (consNegSum g k.toNat) 0 (i + 1))) :
    ∃ st', table acMs (kk + 8) "arr_cons_break_neg" [.ref "Array" aa, .int k] c st =
      (.ok (.int (rangeSum (consNegSum g k.toNat) 0 (xs.length + 1 - k.toNat))), st') ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast] at hfit hfit' ⊢
  obtain ⟨L, hL⟩ : ∃ L, xs.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit hfit2 hfit' ⊢
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  rw [hSd] at hfit hfit' ⊢
  let F : Nat → Int := consNegSum g K
  have hb : ∃ S2, denote (table acMs (kk + 7)) ArrConsBreakVal.«arr_cons_break_neg».body c
        { st with env := ["a", "k"].zip [Value.ref "Array" aa, .int K] } =
        (.ok (.int (rangeSum F 0 S)), S2) ∧ S2.out = st.out := by
    rw [ArrConsBreakVal.Code.«arr_cons_break_neg_eq»]
    let Et : Nat → Env := fun j => [("t", .int (rangeSum F 0 j)), ("a", Value.ref "Array" aa), ("k", Value.int K)]
    simp only [ArrConsBreakVal.Code.«arr_cons_break_neg», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("a", Value.ref "Array" aa), ("k", Value.int K)] : Env) "t" (Value.int 0) = Et 0 := by
      simp [Et, Env.set, rangeSum_zero]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    have hla : (Et 0).lookup "a" = .ref "Array" aa := by simp [Et, Env.lookup, List.lookup]
    have hlk : (Et 0).lookup "k" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp only [hla, hlk]
    rw [sendBlock_array_enum _ _ (by decide)]
    simp only [blockM, methodKey, show ("Array" ++ "#" ++ "each_cons") = "Array#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = Et i :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := arr_each_cons_stopsGEF (W := fun _ => False) (k := kk + 4) (p := aa) (h := st.heap)
      (acMs_nodef _ (by simp)) id ha hK hK' (by rw [hL]; exact hfuel) (fun _ _ h => h)
      Y { env := Et 0, out := st.out, heap := st.heap, frames := Et 0 :: st.frames } J (fun _ _ => False) trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h => h) ⟨rfl, rfl⟩
      (by
        intro i hil s v ⟨ho, hfr⟩ _ hR
        rw [hL, hSd] at hil
        obtain ⟨⟨q, rfl, hqg⟩, -⟩ := hR
        obtain ⟨ps, hpsd⟩ : ∃ ps, (xs.drop i).take K = ps := ⟨_, rfl⟩
        rw [hpsd] at hqg
        have hpl : ps.length = K := by
          subst hpsd; simp only [List.length_take, List.length_drop, hL]; omega
        have hps : ∀ t (ht : t < ps.length), ps[t] = .int (g (i + t)) := by
          intro t ht
          have ht' : i + t < L := by rw [hpl] at ht; omega
          subst hpsd
          simp only [List.getElem_take, List.getElem_drop]
          exact hx _ (by omega)
        let Ex : Env := (Et i).set "w" (.ref "Array" q)
        have hlt : Ex.lookup "t" = .int (rangeSum F 0 i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlw : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams (Et i) ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, hlw, bindO_ok]
        obtain ⟨hlead, hnext⟩ := leadCount_spec (fun x => decide (0 ≤ g x)) i K
        have hu0 : leadNonneg g i K ≤ ps.length := by rw [hpl]; exact leadCount_le _ _ _
        let call := table acMs (kk + 7)
        let cbN : RubyM Value := do
          if (← binop .lt (← var "y") (← lit 0)).truthy then breakM (← binop .mul (← var "y") (← lit 2)) else pure .nil
        have heval : ∀ t (ht : t < ps.length),
            cbN c (untilStN "y" Ex (rangeSum F 0 i) g i t ps[t] s.out s.heap st.frames) =
            if g (i + t) < 0 then
              (.error (.brk (.int (g (i + t) * 2))), untilStN "y" Ex (rangeSum F 0 i) g i t ps[t] s.out s.heap st.frames)
            else (.ok .nil, untilStN "y" Ex (rangeSum F 0 i) g i t ps[t] s.out s.heap st.frames) := by
          intro t ht
          rw [hps t ht]
          simp only [cbN, untilStN, RubyM.bind_run, var_run, Env.lookup_set_self, bindO_ok, lit_run (fits_zero' c.mode)]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
          simp only [liftE, bindO_ok]
          by_cases hg : g (i + t) < 0
          · have h2 := hfit2 (i + t) (by rw [hpl] at ht; omega)
            simp only [hg, decide_true, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, Env.lookup_set_self, bindO_ok,
              lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 2)]
            rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul h2]
            simp [liftE, breakM_run]
          · simp [hg, Value.truthy]
        have hge : ∀ t (ht : t < ps.length), t < leadNonneg g i K →
            (var "y" : RubyM Value) c (untilStN "y" Ex (rangeSum F 0 i) g i t ps[t] s.out s.heap st.frames) =
            (.ok (.int (g (i + t))), untilStN "y" Ex (rangeSum F 0 i) g i t ps[t] s.out s.heap st.frames) := by
          intro t ht _
          simp only [untilStN, var_run, Env.lookup_set_self, hps t ht]
        obtain ⟨vin, hin, hvA, hvK⟩ := elems_each_add_untilN (y := "y") (by decide) (call := call) (c := c) (H := s.heap)
          (out := s.out) (frames := st.frames) (E := Ex) (base := rangeSum F 0 i) (f := g) (a := i)
          (u0 := leadNonneg g i K) (cb := cbN) (ge := var "y") (w := .int (g (i + leadNonneg g i K) * 2))
          hqg hu0
          (fun t ht hlt => ⟨.nil, by
            rw [heval t ht]
            have := hlead t hlt
            simp only [decide_eq_true_eq] at this
            simp [show ¬ g (i + t) < 0 by omega]⟩)
          (fun h => by
            rw [heval _ h]
            have := hnext (by rw [hpl] at h; exact h)
            simp only [decide_eq_false_iff_not, Int.not_le] at this
            simp [leadNonneg, this])
          hge hlt (by simp [Ex, Et, Env.set])
          (fun u hu => hfit i u hil hu) (by rw [hpl]; omega)
        simp only [cbN, bind_assoc, RubyM.ite_bind, blockM] at hin
        simp only [bind_assoc]
        rw [hin]
        have hE1t : (sumEnv Ex (rangeSum F 0 i) g i (leadNonneg g i K)).lookup "t" =
            .int (rangeSum F 0 i + rangeSum g i (leadNonneg g i K)) := sumEnv_lookup_t hlt _ _ _
        simp only [bindO_ok, assign_run, isAM_run, Env.lookup_set_self]
        by_cases hbr : leadNonneg g i K < ps.length
        · have hvin := hvK hbr
          subst hvin
          have hFi : F i = rangeSum g i (leadNonneg g i K) + g (i + leadNonneg g i K) * 2 := by
            simp only [F, consNegSum, breakNegSum, show leadNonneg g i K < K by omega, ↓reduceIte]
          have hF : rangeSum F 0 (i + 1) =
              rangeSum F 0 i + rangeSum g i (leadNonneg g i K) + g (i + leadNonneg g i K) * 2 := by
            rw [rangeSum_succ, Nat.zero_add, hFi, Int.add_assoc]
          have hadd := hfit' i hil
          rw [hF] at hadd
          have hx : isAVH s.heap (.int (g (i + leadNonneg g i K) * 2)) "Integer" = true := rfl
          simp only [hx, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, Env.lookup_set_of_ne _ _ (show "t" ≠ "x" by decide),
            hE1t, bindO_ok, Env.lookup_set_self]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hadd]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_⟩
          show restoreVars (Et i) ["w", "x"] _ :: st.frames = Et (i + 1) :: st.frames
          by_cases h0 : leadNonneg g i K = 0
          · simp [sumEnv, h0, restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hF, rangeSum_zero]
          · simp [sumEnv, h0, restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hF]
        · have hvin := hvA (by omega)
          subst hvin
          have hFi : F i = rangeSum g i (leadNonneg g i K) := by
            simp only [F, consNegSum, breakNegSum, show ¬ leadNonneg g i K < K by omega, ↓reduceIte, Int.add_zero]
          have hF : rangeSum F 0 (i + 1) = rangeSum F 0 i + rangeSum g i (leadNonneg g i K) := by
            rw [rangeSum_succ, Nat.zero_add, hFi]
          have hx : isAVH s.heap (.ref "Array" q) "Integer" = false := rfl
          simp only [hx, Value.truthy, Bool.false_eq_true, ↓reduceIte, RubyM.pure_run, retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_⟩
          show restoreVars (Et i) ["w", "x"] _ :: st.frames = Et (i + 1) :: st.frames
          by_cases h0 : leadNonneg g i K = 0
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
  exact ⟨_, table_call (m := ArrConsBreakVal.«arr_cons_break_neg») rfl rfl hb, ho⟩

/-- `j` 番目の区切り（`j * K` 番目から `min K (L - j * K)` 個）で足すもの。 -/
def sliceNegSum (g : Nat → Int) (L K j : Nat) : Int := breakNegSum g (j * K) (min K (L - j * K))

/-- **`range_slice_break_neg` の仕様**: Range `lo..hi`（要素の数 `L`、`j` 番目は `lo + j`）について、
`range_slice_break_neg(lo, hi, k)` は、要素を `k` 個ずつに区切った `sliceLen L k` 個の区切りのそれぞれで、前から 0 以上で続く
要素と、そのあとに負の要素があればその2倍を足したもの（`sliceNegSum`）の和を返す。出力は変えない。前提は、`0 < k < 2^62`
（`each_slice` の引数の範囲）、`L` が繰り返しの上限より小さいこと、途中の和と負の要素の2倍が整数のモードに収まること。 -/
theorem range_slice_break_neg_call (kk : Nat) (lo hi k : Int) (c : Ctx) (st : St)
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : rangeLen lo hi false < c.fuel)
    (hfit : ∀ i u : Nat, i < sliceLen (rangeLen lo hi false) k.toNat →
      u ≤ leadNonneg (fun j => lo + j) (i * k.toNat) (min k.toNat (rangeLen lo hi false - i * k.toNat)) →
      Fits c.mode (rangeSum (sliceNegSum (fun j => lo + j) (rangeLen lo hi false) k.toNat) 0 i +
        rangeSum (fun j => lo + j) (i * k.toNat) u))
    (hfit2 : ∀ j : Nat, j < rangeLen lo hi false → Fits c.mode ((lo + j) * 2))
    (hfit' : ∀ i : Nat, i < sliceLen (rangeLen lo hi false) k.toNat →
      Fits c.mode (rangeSum (sliceNegSum (fun j => lo + j) (rangeLen lo hi false) k.toNat) 0 (i + 1))) :
    ∃ st', table acMs (kk + 8) "range_slice_break_neg" [.int lo, .int hi, .int k] c st =
      (.ok (.int (rangeSum (sliceNegSum (fun j => lo + j) (rangeLen lo hi false) k.toNat) 0
        (sliceLen (rangeLen lo hi false) k.toNat))), st') ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast] at hfit hfit' ⊢
  obtain ⟨g, hg⟩ : ∃ g : Nat → Int, (fun j : Nat => lo + j) = g := ⟨_, rfl⟩
  rw [hg] at hfit hfit' ⊢
  have hgj : ∀ j : Nat, g j = lo + j := fun j => by rw [← hg]
  obtain ⟨L, hL⟩ : ∃ L, rangeLen lo hi false = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit hfit2 hfit' ⊢
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen L K = S := ⟨_, rfl⟩
  have hSiff : ∀ j, j < S ↔ j * K < L := fun j => by rw [← hSd]; exact lt_sliceLen_iff hK
  rw [hSd] at hfit hfit' ⊢
  let F : Nat → Int := sliceNegSum g L K
  have hb : ∃ S2, denote (table acMs (kk + 7)) ArrConsBreakVal.«range_slice_break_neg».body c
        { st with env := ["lo", "hi", "k"].zip [Value.int lo, .int hi, .int K] } =
        (.ok (.int (rangeSum F 0 S)), S2) ∧ S2.out = st.out := by
    rw [ArrConsBreakVal.Code.«range_slice_break_neg_eq»]
    let Et : Nat → Env := fun j =>
      [("t", .int (rangeSum F 0 j)), ("lo", Value.int lo), ("hi", Value.int hi), ("k", Value.int K)]
    simp only [ArrConsBreakVal.Code.«range_slice_break_neg», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("lo", Value.int lo), ("hi", Value.int hi), ("k", Value.int K)] : Env) "t" (Value.int 0) =
        Et 0 := by
      simp [Et, Env.set, rangeSum_zero]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    have hlo : (Et 0).lookup "lo" = .int lo := by simp [Et, Env.lookup, List.lookup]
    have hhi : (Et 0).lookup "hi" = .int hi := by simp [Et, Env.lookup, List.lookup]
    have hlk : (Et 0).lookup "k" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp only [hlo, hhi]
    rw [rangeM_run, bindO_ok]
    rw [sendBlock_range_enum _ _ _ _ (by decide)]
    simp only [blockM, methodKey, show ("Range" ++ "#" ++ "each_slice") = "Range#each_slice" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = Et i :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := range_each_slice_stopsGEF (W := fun _ => False) (k := kk + 4) (lo := lo) (up := hi)
      (x := false) (h := st.heap) (acMs_nodef _ (by simp)) hK hK' (by rw [hL]; exact hfuel)
      Y { env := Et 0, out := st.out, heap := st.heap, frames := Et 0 :: st.frames } J (fun _ _ => False) trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h => h) ⟨rfl, rfl⟩
      (by
        intro i hil s v ⟨ho, hfr⟩ _ hR
        rw [hL, hSd] at hil
        obtain ⟨⟨q, rfl, hqg⟩, -⟩ := hR
        have hjL : i * K < L := (hSiff _).1 hil
        obtain ⟨ps, hpsd⟩ : ∃ ps, sliceAt (rangeVals lo hi false) K i = ps := ⟨_, rfl⟩
        rw [hpsd] at hqg
        have hpl : ps.length = min K (L - i * K) := by
          subst hpsd; simp [sliceAt, List.length_take, List.length_drop, hL]
        have hps : ∀ t (ht : t < ps.length), ps[t] = .int (g (i * K + t)) := by
          intro t ht
          have ht' : i * K + t < L := by rw [hpl] at ht; omega
          subst hpsd
          simp only [sliceAt, List.getElem_take, List.getElem_drop]
          rw [rangeVals_getElem, hgj]
        let Ex : Env := (Et i).set "s" (.ref "Array" q)
        have hlt : Ex.lookup "t" = .int (rangeSum F 0 i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams (Et i) ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, hls, bindO_ok]
        let M := min K (L - i * K)
        obtain ⟨hlead, hnext⟩ := leadCount_spec (fun x => decide (0 ≤ g x)) (i * K) M
        have hu0 : leadNonneg g (i * K) M ≤ ps.length := by rw [hpl]; exact leadCount_le _ _ _
        let call := table acMs (kk + 7)
        let cbN : RubyM Value := do
          if (← binop .lt (← var "y") (← lit 0)).truthy then breakM (← binop .mul (← var "y") (← lit 2)) else pure .nil
        have heval : ∀ t (ht : t < ps.length),
            cbN c (untilStN "y" Ex (rangeSum F 0 i) g (i * K) t ps[t] s.out s.heap st.frames) =
            if g (i * K + t) < 0 then
              (.error (.brk (.int (g (i * K + t) * 2))),
                untilStN "y" Ex (rangeSum F 0 i) g (i * K) t ps[t] s.out s.heap st.frames)
            else (.ok .nil, untilStN "y" Ex (rangeSum F 0 i) g (i * K) t ps[t] s.out s.heap st.frames) := by
          intro t ht
          rw [hps t ht]
          simp only [cbN, untilStN, RubyM.bind_run, var_run, Env.lookup_set_self, bindO_ok, lit_run (fits_zero' c.mode)]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
          simp only [liftE, bindO_ok]
          by_cases hg0 : g (i * K + t) < 0
          · have h2 := hfit2 (i * K + t) (by rw [hpl] at ht; omega)
            rw [← hgj] at h2
            simp only [hg0, decide_true, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, Env.lookup_set_self, bindO_ok,
              lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 2)]
            rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul h2]
            simp [liftE, breakM_run]
          · simp [hg0, Value.truthy]
        have hge : ∀ t (ht : t < ps.length), t < leadNonneg g (i * K) M →
            (var "y" : RubyM Value) c (untilStN "y" Ex (rangeSum F 0 i) g (i * K) t ps[t] s.out s.heap st.frames) =
            (.ok (.int (g (i * K + t))), untilStN "y" Ex (rangeSum F 0 i) g (i * K) t ps[t] s.out s.heap st.frames) := by
          intro t ht _
          simp only [untilStN, var_run, Env.lookup_set_self, hps t ht]
        obtain ⟨vin, hin, hvA, hvK⟩ := elems_each_add_untilN (y := "y") (by decide) (call := call) (c := c) (H := s.heap)
          (out := s.out) (frames := st.frames) (E := Ex) (base := rangeSum F 0 i) (f := g) (a := i * K)
          (u0 := leadNonneg g (i * K) M) (cb := cbN) (ge := var "y") (w := .int (g (i * K + leadNonneg g (i * K) M) * 2))
          hqg hu0
          (fun t ht hlt => ⟨.nil, by
            rw [heval t ht]
            have := hlead t hlt
            simp only [decide_eq_true_eq] at this
            simp [show ¬ g (i * K + t) < 0 by omega]⟩)
          (fun h => by
            rw [heval _ h]
            have := hnext (by rw [hpl] at h; exact h)
            simp only [decide_eq_false_iff_not, Int.not_le] at this
            simp [leadNonneg, this])
          hge hlt (by simp [Ex, Et, Env.set])
          (fun u hu => hfit i u hil hu) (by rw [hpl]; omega)
        simp only [cbN, bind_assoc, RubyM.ite_bind, blockM] at hin
        simp only [bind_assoc]
        rw [hin]
        have hE1t : (sumEnv Ex (rangeSum F 0 i) g (i * K) (leadNonneg g (i * K) M)).lookup "t" =
            .int (rangeSum F 0 i + rangeSum g (i * K) (leadNonneg g (i * K) M)) := sumEnv_lookup_t hlt _ _ _
        simp only [bindO_ok, assign_run, isAM_run, Env.lookup_set_self]
        by_cases hbr : leadNonneg g (i * K) M < ps.length
        · have hvin := hvK hbr
          subst hvin
          have hFi : F i = rangeSum g (i * K) (leadNonneg g (i * K) M) + g (i * K + leadNonneg g (i * K) M) * 2 := by
            simp only [F, sliceNegSum, breakNegSum, show leadNonneg g (i * K) M < M by omega, ↓reduceIte, M]
          have hF : rangeSum F 0 (i + 1) =
              rangeSum F 0 i + rangeSum g (i * K) (leadNonneg g (i * K) M) + g (i * K + leadNonneg g (i * K) M) * 2 := by
            rw [rangeSum_succ, Nat.zero_add, hFi, Int.add_assoc]
          have hadd := hfit' i hil
          rw [hF] at hadd
          have hx : isAVH s.heap (.int (g (i * K + leadNonneg g (i * K) M) * 2)) "Integer" = true := rfl
          simp only [hx, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, Env.lookup_set_of_ne _ _ (show "t" ≠ "x" by decide),
            hE1t, bindO_ok, Env.lookup_set_self]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hadd]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_⟩
          show restoreVars (Et i) ["s", "x"] _ :: st.frames = Et (i + 1) :: st.frames
          by_cases h0 : leadNonneg g (i * K) M = 0
          · simp [sumEnv, h0, restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hF, rangeSum_zero]
          · simp [sumEnv, h0, restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hF]
        · have hvin := hvA (by omega)
          subst hvin
          have hFi : F i = rangeSum g (i * K) (leadNonneg g (i * K) M) := by
            simp only [F, sliceNegSum, breakNegSum, show ¬ leadNonneg g (i * K) M < M by omega, ↓reduceIte, Int.add_zero, M]
          have hF : rangeSum F 0 (i + 1) = rangeSum F 0 i + rangeSum g (i * K) (leadNonneg g (i * K) M) := by
            rw [rangeSum_succ, Nat.zero_add, hFi]
          have hx : isAVH s.heap (.ref "Array" q) "Integer" = false := rfl
          simp only [hx, Value.truthy, Bool.false_eq_true, ↓reduceIte, RubyM.pure_run, retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_⟩
          show restoreVars (Et i) ["s", "x"] _ :: st.frames = Et (i + 1) :: st.frames
          by_cases h0 : leadNonneg g (i * K) M = 0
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
  exact ⟨_, table_call (m := ArrConsBreakVal.«range_slice_break_neg») rfl rfl hb, ho⟩

end SpinelSem.Specs.ArrConsBreakVal
