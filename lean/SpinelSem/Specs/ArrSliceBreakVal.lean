import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrSliceBreakVal
import SpinelSem.HashSliceConsDirectLemmas
import SpinelSem.ArrSliceEnumrLemmas
import SpinelSem.ExcLemmas
import SpinelSem.EnumrRevChainLemmas

/-!
# tests/programs/arr_slice_break_val.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrSliceBreakVal.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrSliceBreakVal.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrSliceBreakVal.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrSliceBreakVal

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/arr_slice_break_val.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrSliceBreakVal.program =
      { stdout := "1\n6\n0\n-2\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- arr_slice_break_val.rb のメソッド表。 -/
def asMs : Methods := [ArrSliceBreakVal.«arr_slice_break_neg»]

/-!
### 配列の区切りごとに、負の要素の手前までの要素と、その負の要素の2倍を足す

`arr_slice_break_neg(a, k)` は `a.each_slice(k) { |s| x = s.each { |y| break y * 2 if y < 0; t += y };
t += x if x.is_a?(Integer) }`。外は組み込みの配列の `each_slice`（`each_slice_stops`）、内は `elems_each_add_untilN`（要素は組でなく
整数、ブロックの引数は `y`）。内の `each` は、回し切れば区切りの配列を、`break` したら整数を返すので、`is_a?(Integer)` で
`break` したかを見分ける。
-/

/-- **`j` 番目の区切りで足す要素の数**: 区切り（`j * K` 番目から `min K (L - j * K)` 個）の前から、0 以上で続く要素の数。 -/
def sliceNonnegLen (g : Nat → Int) (L K j : Nat) : Nat :=
  leadCount (fun x => decide (0 ≤ g x)) (j * K) (min K (L - j * K))

/-- **`j` 番目の区切りで足すもの**: 前から 0 以上で続く要素の和と、その次の要素（あれば負）の2倍。 -/
def sliceBreakNegSum (g : Nat → Int) (L K j : Nat) : Int :=
  rangeSum g (j * K) (sliceNonnegLen g L K j) +
    if sliceNonnegLen g L K j < min K (L - j * K) then g (j * K + sliceNonnegLen g L K j) * 2 else 0

/-- **`arr_slice_break_neg` の仕様**: 番地 `aa` の配列 `xs`（`L = xs.length`）の `j` 番目が整数 `g j` のとき、
`arr_slice_break_neg(a, k)` は、要素を `K` 個ずつに区切った `sliceLen L K` 個の区切りのそれぞれで、前から 0 以上で続く要素と、
そのあとに負の要素があればその2倍を足したもの（`sliceBreakNegSum`）の和を返す。出力は変えない。前提は、`0 < K`、`L` が
繰り返しの上限より小さいこと、途中の和と負の要素の2倍が整数のモードに収まること。 -/
theorem arr_slice_break_neg_call (kk aa : Nat) (xs : List Value) (K : Nat) (c : Ctx) (st : St) (g : Nat → Int)
    (ha : arrGet st.heap aa = some xs) (hx : ∀ j (hj : j < xs.length), xs[j] = .int (g j))
    (hK : 0 < K) (hfuel : xs.length < c.fuel)
    (hfit : ∀ i u : Nat, i < sliceLen xs.length K → u ≤ sliceNonnegLen g xs.length K i →
      Fits c.mode (rangeSum (sliceBreakNegSum g xs.length K) 0 i + rangeSum g (i * K) u))
    (hfit2 : ∀ j, j < xs.length → Fits c.mode (g j * 2))
    (hfit' : ∀ i : Nat, i < sliceLen xs.length K →
      Fits c.mode (rangeSum (sliceBreakNegSum g xs.length K) 0 (i + 1))) :
    ∃ st', table asMs (kk + 1) "arr_slice_break_neg" [.ref "Array" aa, .int K] c st =
      (.ok (.int (rangeSum (sliceBreakNegSum g xs.length K) 0 (sliceLen xs.length K))), st') ∧
      st'.out = st.out := by
  obtain ⟨L, hL⟩ : ∃ L, xs.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit hfit2 hfit' ⊢
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen L K = S := ⟨_, rfl⟩
  have hSiff : ∀ j, j < S ↔ j * K < L := fun j => by rw [← hSd]; exact lt_sliceLen_iff hK
  have hSL : S ≤ L := hSd ▸ sliceLen_le hK
  rw [hSd] at hfit hfit' ⊢
  let F : Nat → Int := sliceBreakNegSum g L K
  let call := table asMs kk
  have hb : ∃ S2, denote call ArrSliceBreakVal.«arr_slice_break_neg».body c
        { st with env := ["a", "k"].zip [Value.ref "Array" aa, .int K] } =
        (.ok (.int (rangeSum F 0 S)), S2) ∧ S2.out = st.out := by
    rw [ArrSliceBreakVal.Code.«arr_slice_break_neg_eq»]
    let Et : Nat → Env := fun j => [("t", .int (rangeSum F 0 j)), ("a", Value.ref "Array" aa), ("k", Value.int K)]
    simp only [ArrSliceBreakVal.Code.«arr_slice_break_neg», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("a", Value.ref "Array" aa), ("k", Value.int K)] : Env) "t" (Value.int 0) = Et 0 := by
      simp [Et, Env.set, rangeSum_zero]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    have hla : (Et 0).lookup "a" = .ref "Array" aa := by simp [Et, Env.lookup, List.lookup]
    have hlk : (Et 0).lookup "k" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp only [hla, hlk]
    rw [sendBlock_array]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["s"] ["s", "x"] _).run ws c s) = B
    let I : Nat → St → Prop := fun i s => s.env = Et i ∧ s.out = st.out ∧ s.frames = st.frames ∧
      arrGet s.heap aa = some xs
    rcases each_slice_stops (mode := c.mode) (blk := B) (k := K) (xs := xs) (bound := c.fuel)
      (st := { env := Et 0, out := st.out, heap := st.heap, frames := st.frames }) hK I (fun _ _ => False) (fun _ _ h => h.2.2.2)
      (by
        intro i hil s ⟨he, ho, hfr, hag⟩
        left
        rw [hL, hSd] at hil
        have hjL : i * K < L := (hSiff _).1 hil
        let q := s.heap.length
        let H := s.heap ++ [.arr (sliceAt xs K i)]
        let ps := sliceAt xs K i
        have hqg : arrGet H q = some ps := arrGet_append_self _ _
        have hpl : ps.length = min K (L - i * K) := by
          simp [ps, sliceAt, List.length_take, List.length_drop, hL]
        have hps : ∀ t (ht : t < ps.length), ps[t] = .int (g (i * K + t)) := by
          intro t ht
          have ht' : i * K + t < L := by rw [hpl] at ht; omega
          simp only [ps, sliceAt, List.getElem_take, List.getElem_drop]
          exact hx _ (by omega)
        let Ex : Env := (Et i).set "s" (.ref "Array" q)
        have hlt : Ex.lookup "t" = .int (rangeSum F 0 i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup]
        obtain ⟨hlead, hnext⟩ := leadCount_spec (fun x => decide (0 ≤ g x)) (i * K) (min K (L - i * K))
        have hu0 : sliceNonnegLen g L K i ≤ ps.length := by rw [hpl]; exact leadCount_le _ _ _
        let cbN : RubyM Value := do
          if (← binop .lt (← var "y") (← lit 0)).truthy then breakM (← binop .mul (← var "y") (← lit 2)) else pure .nil
        have heval : ∀ t (ht : t < ps.length),
            cbN c (untilStN "y" Ex (rangeSum F 0 i) g (i * K) t ps[t] s.out H s.frames) =
            if g (i * K + t) < 0 then
              (.error (.brk (.int (g (i * K + t) * 2))), untilStN "y" Ex (rangeSum F 0 i) g (i * K) t ps[t] s.out H s.frames)
            else (.ok .nil, untilStN "y" Ex (rangeSum F 0 i) g (i * K) t ps[t] s.out H s.frames) := by
          intro t ht
          rw [hps t ht]
          simp only [cbN, untilStN, RubyM.bind_run, var_run, Env.lookup_set_self, bindO_ok, lit_run (fits_zero' c.mode)]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
          simp only [liftE, bindO_ok]
          by_cases hg : g (i * K + t) < 0
          · have h2 := hfit2 (i * K + t) (by rw [hpl] at ht; omega)
            simp only [hg, decide_true, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, Env.lookup_set_self, bindO_ok,
              lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 2)]
            rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul h2]
            simp [liftE, breakM_run]
          · simp [hg, Value.truthy]
        have hge : ∀ t (ht : t < ps.length), t < sliceNonnegLen g L K i →
            (var "y" : RubyM Value) c (untilStN "y" Ex (rangeSum F 0 i) g (i * K) t ps[t] s.out H s.frames) =
            (.ok (.int (g (i * K + t))), untilStN "y" Ex (rangeSum F 0 i) g (i * K) t ps[t] s.out H s.frames) := by
          intro t ht _
          simp only [untilStN, var_run, Env.lookup_set_self, hps t ht]
        obtain ⟨vin, hin, hvA, hvK⟩ := elems_each_add_untilN (y := "y") (by decide) (call := call) (c := c) (H := H)
          (out := s.out) (frames := s.frames) (E := Ex) (base := rangeSum F 0 i) (f := g) (a := i * K)
          (u0 := sliceNonnegLen g L K i) (cb := cbN) (ge := var "y") (w := .int (g (i * K + sliceNonnegLen g L K i) * 2))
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
            simp [sliceNonnegLen, this])
          hge hlt (by simp [Ex, Et, Env.set])
          (fun u hu => hfit i u hil hu) (by rw [hpl]; omega)
        subst hB
        obtain ⟨env0, out0, heap0, fr0⟩ := s
        simp only at he ho hfr hag
        subst he
        subst ho hfr
        simp only [Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
          bindParams, List.headD_cons, RubyM.bind_run, var_run]
        simp only [cbN, bind_assoc, RubyM.ite_bind, blockM] at hin
        simp only [Env.lookup_set_self, bindO_ok, bind_assoc]
        rw [hin]
        have hE1t : (sumEnv Ex (rangeSum F 0 i) g (i * K) (sliceNonnegLen g L K i)).lookup "t" =
            .int (rangeSum F 0 i + rangeSum g (i * K) (sliceNonnegLen g L K i)) := sumEnv_lookup_t hlt _ _ _
        have hag' : arrGet (heap0 ++ [HeapObj.arr (sliceAt xs K i)]) aa = some xs := arrGet_append_left hag
        simp only [bindO_ok, assign_run, isAM_run, Env.lookup_set_self]
        by_cases hbr : sliceNonnegLen g L K i < ps.length
        · have hvin := hvK hbr
          subst hvin
          have hFi : F i = rangeSum g (i * K) (sliceNonnegLen g L K i) + g (i * K + sliceNonnegLen g L K i) * 2 := by
            simp only [F, sliceBreakNegSum, show sliceNonnegLen g L K i < min K (L - i * K) by omega, ↓reduceIte]
          have hF : rangeSum F 0 (i + 1) =
              rangeSum F 0 i + rangeSum g (i * K) (sliceNonnegLen g L K i) + g (i * K + sliceNonnegLen g L K i) * 2 := by
            rw [rangeSum_succ, Nat.zero_add, hFi, Int.add_assoc]
          have hadd := hfit' i hil
          rw [hF] at hadd
          have hx : isAVH H (.int (g (i * K + sliceNonnegLen g L K i) * 2)) "Integer" = true := rfl
          simp only [hx, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, Env.lookup_set_of_ne _ _ (show "t" ≠ "x" by decide),
            hE1t, bindO_ok, Env.lookup_set_self]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hadd]
          simp only [liftE, bindO_ok, assign_run, handleO, excO]
          refine ⟨_, _, rfl, ?_, rfl, rfl, hag'⟩
          show restoreVars (Et i) ["s", "x"] _ = Et (i + 1)
          by_cases h0 : sliceNonnegLen g L K i = 0
          · simp [sumEnv, h0, restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hF, rangeSum_zero]
          · simp [sumEnv, h0, restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hF]
        · have hvin := hvA (by omega)
          subst hvin
          have hFi : F i = rangeSum g (i * K) (sliceNonnegLen g L K i) := by
            simp only [F, sliceBreakNegSum, show ¬ sliceNonnegLen g L K i < min K (L - i * K) by omega, ↓reduceIte,
              Int.add_zero]
          have hF : rangeSum F 0 (i + 1) = rangeSum F 0 i + rangeSum g (i * K) (sliceNonnegLen g L K i) := by
            rw [rangeSum_succ, Nat.zero_add, hFi]
          have hx : isAVH H (.ref "Array" q) "Integer" = false := rfl
          simp only [hx, Value.truthy, Bool.false_eq_true, ↓reduceIte, RubyM.pure_run, handleO, excO]
          refine ⟨_, _, rfl, ?_, rfl, rfl, hag'⟩
          show restoreVars (Et i) ["s", "x"] _ = Et (i + 1)
          by_cases h0 : sliceNonnegLen g L K i = 0
          · simp [sumEnv, h0, restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hF, rangeSum_zero]
          · simp [sumEnv, h0, restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hF])
      (by rw [hL, hSd]; omega) ⟨rfl, rfl, rfl, ha⟩ with ⟨s', h, hI⟩ | ⟨e, s', h, hf⟩
    · rw [hL, hSd] at hI
      obtain ⟨he, ho, -, -⟩ := hI
      refine ⟨_, ?_, ho⟩
      erw [h]
      simp [bindO, he, Et, Env.lookup]
    · exact hf.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrSliceBreakVal.«arr_slice_break_neg») rfl rfl hb, ho⟩

end SpinelSem.Specs.ArrSliceBreakVal
