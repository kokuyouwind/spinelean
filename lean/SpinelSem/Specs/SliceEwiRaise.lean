import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SliceEwiRaise
import SpinelSem.Specs.SliceConsRaise

/-!
# tests/programs/slice_ewi_raise.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SliceEwiRaise.Code.<メソッド名>`）と、
それが評価器と一致すること（`SliceEwiRaise.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SliceEwiRaise.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SliceEwiRaise

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/slice_ewi_raise.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SliceEwiRaise.program =
      { stdout := "4\n7\n0\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `each_slice` の区切りを `each_with_index` で回し、ブロックが例外で抜ける

`slice_ewi_raise(n, k, m)` は `n.times.each_slice(k).each_with_index { |s, i| raise IndexError if i >= m; t += s.length }` を
`rescue IndexError` で囲む。`n.times.each_slice(k)` の Enumerator の `%each_pack`（`revChainS_each_slice_stopsE` を
`enumr_slice_enumr_chunkStopsE` で Enumerator にしたもの）を、`each_with_index` の一般の仕様 `enumr_each_with_index_stopsE` に渡す。
`i` 回目（0 から）のブロックは `i` 番目の区切りと添字 `i` を受け、`i ≥ m` なら IndexError で抜ける。
-/

/-- slice_ewi_raise.rb のメソッド表。 -/
def seMs : Methods := [SliceEwiRaise.«slice_ewi_raise»]

theorem seMs_free : EnumrFree seMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem seMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#each_slice&", "Enumerator#reverse_each&", "Enumerator#each_with_index&", "Enumerator#%each_pack&",
      "Enumerator#each_slice", "Integer#times"]) :
    NoDef seMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- **`slice_ewi_raise` の仕様**: `slice_ewi_raise(n, k, m)` は `min n.toNat (m.toNat * k)` を返す（`0, 1, …, n - 1` を `k` 個ずつに
区切り、最初の `m` 個の区切りの長さを足す。`m + 1` 個目で IndexError で抜け、`rescue` に来る）。出力は変えない。前提は、
`0 < k < 2^62`（`each_slice` の引数の範囲）、`n` が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より小さいこと）。 -/
theorem slice_ewi_raise_call (kk : Nat) (n k m : Int) (c : Ctx) (st : St) (hk : 0 < k) (hk' : k < 2 ^ 62)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807) :
    ∃ st', table seMs (kk + 6) "slice_ewi_raise" [.int n, .int k, .int m] c st =
      (.ok (.int (min n.toNat (m.toNat * k.toNat) : Nat)), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  let L := n.toNat
  let M := m.toNat
  let S := sliceLen L K
  have hSL : S ≤ L := sliceLen_le hK
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L + 1 → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  have hb : ∃ S2, denote (table seMs (kk + 5)) SliceEwiRaise.«slice_ewi_raise».body c
        { st with env := ["n", "k", "m"].zip [Value.int n, .int K, .int m] } =
        (.ok (.int (min L (M * K) : Nat)), S2) ∧ S2.out = st.out := by
    rw [SliceEwiRaise.Code.«slice_ewi_raise_eq»]
    let Et : Nat → Env := fun j => [("t", .int (min L (j * K) : Nat)), ("n", Value.int n), ("k", Value.int K),
      ("m", Value.int m)]
    simp only [SliceEwiRaise.Code.«slice_ewi_raise», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("n", Value.int n), ("k", Value.int K), ("m", Value.int m)] : Env) "t" (Value.int 0) = Et 0 := by
      simp [Et, Env.set]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have hn : (Et 0).lookup "n" = .int n := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hn, bindO_ok]
    obtain ⟨fs1, htimes, hA⟩ := times_enumr (ms := seMs) (k := kk + 3) (n := n) (c := c) (st := S0) seMs_free
      (seMs_nodef _ (by simp))
    erw [htimes]
    simp only [bindO_ok]
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_slice_enumr (ms := seMs) (k := kk + 3) (b := n0) (c := c)
      (st := { S0 with heap := H1 }) (n := K) seMs_free (seMs_nodef _ (by simp)) (by omega) (by omega)
    erw [hsl]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each_with_index") = "Enumerator#each_with_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let d := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    have hH2 : H1 ++ [HeapObj.fields fs2] = H2 := rfl
    simp only [show List.length H1 = d from rfl, hH2]
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hsrc : RevChainS H2 (.times n) (timesVals n) 0 n0 :=
      ⟨fsA, fieldsGet_append_list hfA _, hrA, hmA, rfl⟩
    have hin := revChainS_each_slice_stopsE (k := kk) (n := K) seMs_free (seMs_nodef _ (by simp)) (seMs_nodef _ (by simp))
      hsrc hK hK' (by simpa using hfuel) (by simpa using hmode)
    have hb := enumr_slice_enumr_chunkStopsE (k := kk) (seMs_nodef _ (by simp)) (fun h => h) hf2 hr2 hm2 ha2 hin
    let J : Nat → St → Prop := fun i s => i ≤ M ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ M < S ∧
      s.out = st.out ∧ s.frames = Et M :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := enumr_each_with_index_stopsE (W := fun _ => False) (k := kk) (Pa := fun _ => True)
      (seMs_nodef _ (by simp)) hb
      (hmode.imp id (fun h => by have := hSL; simp [S, L] at this ⊢; omega))
      Y { env := Et 0, out := st.out, heap := H2, frames := Et 0 :: st.frames } J Q trivial (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiM, ho, hfr⟩ _ hR
        obtain ⟨q, rfl, hq⟩ := hR
        have hiS : i < S := by simpa [S, L] using hil
        let Ex : Env := ((Et i).set "s" (.ref "Array" q)).set "i" (.int i)
        have hbind : bindParams (Et i) ["s", "i"] (yieldArgs ["s", "i"] [Value.ref "Array" q, .int i] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int i := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (min L (i * K) : Nat) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp only [liftE, bindO_ok]
        by_cases hge : ((i : Nat) : Int) ≥ m
        · -- 添字が m に届いた: IndexError で抜ける
          have hiM' : i = M := by omega
          right; right
          simp only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["s", "i"] Ex :: st.frames = Et M :: st.frames
          rw [← hiM']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiM' : i + 1 ≤ M := by omega
          have hlen : (sliceAt (revIter 0 (timesVals n)) K i).length = min K (L - i * K) := by
            rw [Specs.SliceConsRaise.sliceAt_length_min]; simp [L]
          have hsum := Specs.SliceConsRaise.slice_sum_step L K i
          have hfs : Fits c.mode (((min L (i * K) : Nat) : Int) + ((min K (L - i * K) : Nat) : Int)) :=
            hfitL _ (by omega) (by omega)
          simp only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hls, dispatch_array]
          simp only [arraySendO, hq, hlen, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiM', ho, ?_⟩
          show restoreVars (Et i) ["s", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          have hsum' : ((min L (i * K) : Nat) : Int) + ((min K (L - i * K) : Nat) : Int) = ((min L ((i + 1) * K) : Nat) : Int) := by
            rw [← hsum]; push_cast; rfl
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hsum'])
    simp only [timesVals_length] at hcase
    rcases hcase with ⟨v', rfl, -, -, hSM, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hMS, ho, hfr⟩
    · -- 区切りを回し切った: t は min L (S * K) = L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et S, frames := st.frames }, ?_, ho⟩
      have h1 : min L (S * K) = min L (M * K) := by
        have e1 : L ≤ S * K := le_sliceLen_mul L hK
        have e2 : S * K ≤ M * K := Nat.mul_le_mul_right K (by simpa [S] using hSM)
        rw [Nat.min_eq_left e1, Nat.min_eq_left (Nat.le_trans e1 e2)]
      simp [rescueO, bindO, Et, Env.lookup, List.lookup]
      exact ⟨by exact_mod_cast h1, rfl⟩
    · -- m.toNat + 1 個目の区切りで IndexError: t は min L (M * K)
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO, RevEwiRaise.indexError_catches]
      refine ⟨{ s' with env := Et M, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := SliceEwiRaise.«slice_ewi_raise») rfl rfl hb, ho⟩

end SpinelSem.Specs.SliceEwiRaise
