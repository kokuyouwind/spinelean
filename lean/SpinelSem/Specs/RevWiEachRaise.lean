import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RevWiEachRaise
import SpinelSem.Specs.RevWiRaise

/-!
# tests/programs/rev_wi_each_raise.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RevWiEachRaise.Code.<メソッド名>`）と、
それが評価器と一致すること（`RevWiEachRaise.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RevWiEachRaise.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RevWiEachRaise

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/rev_wi_each_raise.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RevWiEachRaise.program =
      { stdout := "20\n10\n0\n0\n65\n19\n0\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 添字が上限を越えたら例外で抜ける `n.times.reverse_each.with_index(1).each { ... }`

`rev_weach(n, m)` は `n.times.reverse_each.with_index(1).each { |x, i| raise IndexError if i > m; t += x * i }` を
`rescue IndexError` で囲む。`reverse_each` で1段包んだ `n.times` の `with_index(1)` の Enumerator の `each` の例外で抜けてよい形
`revChainS_wi_each_stopsE` を使う。`i` 回目（0 から）のブロックは `n.toNat - 1 - i` と添字 `1 + i` を受ける。
-/

def rweMs : Methods := [RevWiEachRaise.«rev_weach», RevWiEachRaise.«range_rev_weach»]

theorem rweMs_free : EnumrFree rweMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem rweMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#each&", "Enumerator#%with_index_each&", "Enumerator#%each_pack&", "Enumerator#reverse_each&",
      "Enumerator#with_index", "Enumerator#reverse_each", "Integer#times", "Range#each"]) : NoDef rweMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- **`rev_weach` の仕様**: `rev_weach(n, m)` は、`n.toNat - 1, n.toNat - 2, …` のうち最初の `min n.toNat m.toNat` 個に
添字（1 から）を掛けた和を返す。出力は変えない。前提は、回数が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の
上限より小さいこと）、添字・積・途中の和が整数のモードに収まること。 -/
theorem rev_weach_call (k : Nat) (n m : Int) (c : Ctx) (st : St)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ n.toNat →
      Fits c.mode (1 + j) ∧ Fits c.mode (((n.toNat - 1 - j : Nat) : Int) * (1 + j)) ∧
        Fits c.mode (TimesStops.rsumTo n.toNat j)) :
    ∃ st', table rweMs (k + 9) "rev_weach" [.int n, .int m] c st =
      (.ok (.int (TimesStops.rsumTo n.toNat (min n.toNat m.toNat))), st') ∧ st'.out = st.out := by
  obtain ⟨L, hL⟩ : ∃ L, n.toNat = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit hmode ⊢
  let K := m.toNat
  have hb : ∃ S2, denote (table rweMs (k + 8)) RevWiEachRaise.«rev_weach».body c
        { st with env := ["n", "m"].zip [Value.int n, .int m] } =
        (.ok (.int (TimesStops.rsumTo L (min L K))), S2) ∧ S2.out = st.out := by
    rw [RevWiEachRaise.Code.«rev_weach_eq»]
    let E0 : Env := [("n", Value.int n), ("m", Value.int m)]
    let Et : Nat → Env := fun j => [("t", .int (TimesStops.rsumTo L j)), ("n", Value.int n), ("m", Value.int m)]
    simp -implicitDefEqProofs only [RevWiEachRaise.Code.«rev_weach», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : E0.set "t" (Value.int 0) = Et 0 := by simp [Et, E0, Env.set, TimesStops.rsumTo]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("n", Value.int n), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    let S0 : St := { st with env := Et 0 }
    obtain ⟨fs1, htimes, hA⟩ := times_enumr (ms := rweMs) (k := k + 6) (n := n) (c := c) (st := S0) rweMs_free
      (rweMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    have hn : (Et 0).lookup "n" = .int n := by simp [Et, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [rescueM, RubyM.bind_run, var_run, hn, bindO_ok]
    erw [htimes]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hrev, hf2, hr2, hm2, -⟩ := enumr_reverse_each_enumr (ms := rweMs) (k := k + 6) (b := n0) (c := c)
      (st := { S0 with heap := H1 }) rweMs_free (rweMs_nodef _ (by simp))
    erw [hrev]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp -implicitDefEqProofs only [bindO_ok, lit_run h1]
    let d := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    obtain ⟨fs3, hwi, hW0⟩ := with_index_enumr (ms := rweMs) (k := k + 6) (b := d) (off := 1) (c := c)
      (st := { S0 with heap := H2 }) rweMs_free (rweMs_nodef _ (by simp))
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each") = "Enumerator#each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let w := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    have hH3 : H2 ++ [HeapObj.fields fs3] = H3 := rfl
    simp -implicitDefEqProofs only [show List.length H2 = w from rfl, hH3]
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hchain2 : RevChainS H2 (.times n) (timesVals n) 1 d :=
      ⟨fs2, n0, by simp [d, H1, n0], hf2, hr2, hm2, fsA, fieldsGet_append_list hfA _, hrA, hmA, rfl⟩
    have hchain : RevChainS H3 _ _ 1 d := hchain2.append [.fields fs3]
    let J : Nat → St → Prop := fun i s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := revChainS_wi_each_stopsE (W := fun _ => False) (k := k) (o := 1) (a := w)
      (h := H3) (L := H3.length) rweMs_free (rweMs_nodef _ (by simp)) (rweMs_nodef _ (by simp))
      (rweMs_nodef _ (by simp)) hchain
      (fun _ h => h.elim) (Nat.le_refl _) (fun _ _ h => h)
      (by simpa [hL] using hfuel) (by simpa [hL] using hmode)
      (fun j hj => (hfit j (by simpa [hL] using hj)).1)
      Y { env := Et 0, out := st.out, heap := H3, frames := Et 0 :: st.frames } J Q hW0.wiRecv rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiK, ho, hfr⟩ _ hR
        obtain ⟨hi', rfl⟩ := hR
        rw [TimesStops.revIter_one_times, hL]
        have hiL : i < L := by simpa [hL] using hil
        let Ex : Env := ((Et i).set "x" (.int ((L - 1 - i : Nat) : Int))).set "i" (.int (1 + i))
        have hbind : bindParams (Et i) ["x", "i"]
            (yieldArgs ["x", "i"] [Value.int ((L - 1 - i : Nat) : Int), .int (1 + i)] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int ((L - 1 - i : Nat) : Int) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int (1 + i) := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (TimesStops.rsumTo L i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        by_cases hgt : 1 + (i : Int) > m
        · -- 添字が m を越えた: IndexError で抜ける
          have hiK' : i = K := by omega
          right; right
          simp -implicitDefEqProofs only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["x", "i"] Ex :: st.frames = Et K :: st.frames
          rw [← hiK']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiK' : i + 1 ≤ K := by omega
          obtain ⟨-, hfm, -⟩ := hfit i (by omega)
          obtain ⟨-, -, hfs⟩ := hfit (i + 1) (by omega)
          simp -implicitDefEqProofs only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp -implicitDefEqProofs only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_⟩
          show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, TimesStops.rsumTo])
    simp -implicitDefEqProofs only [timesVals_length, hL] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLK, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hKL, ho, hfr⟩
    · -- 回し切った: t は rsumTo L L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      simp [rescueO, bindO, Et, Env.lookup, List.lookup, Nat.min_eq_left hLK]
    · -- m.toNat 回目で IndexError: t は rsumTo L K
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun
      erw [hcb]
      simp -implicitDefEqProofs only [excFix_exc, popFrameSt, hfr, rescueO, WiEachStops.indexError_catches]
      refine ⟨{ s' with env := Et K, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup, Nat.min_eq_right (Nat.le_of_lt hKL)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RevWiEachRaise.«rev_weach») rfl rfl hb, ho⟩

/-!
### 添字が上限を越えたら例外で抜ける `(lo..hi).each.reverse_each.with_index(1).each { ... }`

`range_rev_weach(lo, hi, m)` は `rev_weach` の一番内側を Range の `each` の Enumerator にしたもの。`i` 回目（0 から）の
ブロックは後ろから `i` 番目の要素 `lo + (L - 1 - i)`（`L` は Range の長さ）と添字 `1 + i` を受ける。
-/

/-- **`range_rev_weach` の仕様**: `range_rev_weach(lo, hi, m)` は、`hi, hi - 1, …, lo` のうち最初の
`min L m.toNat` 個（`L` は Range の長さ）に添字（1 から）を掛けた和を返す。出力は変えない。前提は、要素の数が繰り返しの上限より
小さいこと（Spinel モードでは `Integer` の上限より小さいこと）、添字・積・途中の和が整数のモードに収まること。 -/
theorem range_rev_weach_call (k : Nat) (lo hi m : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo hi false < c.fuel) (hmode : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false →
      Fits c.mode (1 + j) ∧ Fits c.mode ((lo + ((rangeLen lo hi false - 1 - j : Nat) : Int)) * (1 + j)) ∧
        Fits c.mode (RevWiRaise.rrsumTo lo (rangeLen lo hi false) j)) :
    ∃ st', table rweMs (k + 9) "range_rev_weach" [.int lo, .int hi, .int m] c st =
      (.ok (.int (RevWiRaise.rrsumTo lo (rangeLen lo hi false) (min (rangeLen lo hi false) m.toNat))), st') ∧ st'.out = st.out := by
  obtain ⟨L, hL⟩ : ∃ L, rangeLen lo hi false = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit hmode ⊢
  let K := m.toNat
  have hb : ∃ S2, denote (table rweMs (k + 8)) RevWiEachRaise.«range_rev_weach».body c
        { st with env := ["lo", "hi", "m"].zip [Value.int lo, .int hi, .int m] } =
        (.ok (.int (RevWiRaise.rrsumTo lo L (min L K))), S2) ∧ S2.out = st.out := by
    rw [RevWiEachRaise.Code.«range_rev_weach_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)]
    let Et : Nat → Env := fun j =>
      [("t", .int (RevWiRaise.rrsumTo lo L j)), ("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)]
    simp -implicitDefEqProofs only [RevWiEachRaise.Code.«range_rev_weach», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : E0.set "t" (Value.int 0) = Et 0 := by simp [Et, E0, Env.set, RevWiRaise.rrsumTo]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    let S0 : St := { st with env := Et 0 }
    obtain ⟨fs1, hmk1, hA⟩ := range_each_enumr (ms := rweMs) (k := k + 6) (lo := lo) (up := hi) (x := false) (c := c)
      (st := S0) rweMs_free (rweMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    have hlo : (Et 0).lookup "lo" = .int lo := by simp [Et, Env.lookup, List.lookup]
    have hhi : (Et 0).lookup "hi" = .int hi := by simp [Et, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [rescueM, RubyM.bind_run, var_run, hlo, hhi, rangeM_run, bindO_ok]
    erw [hmk1]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hrev, hf2, hr2, hm2, -⟩ := enumr_reverse_each_enumr (ms := rweMs) (k := k + 6) (b := n0) (c := c)
      (st := { S0 with heap := H1 }) rweMs_free (rweMs_nodef _ (by simp))
    erw [hrev]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp -implicitDefEqProofs only [bindO_ok, lit_run h1]
    let d := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    obtain ⟨fs3, hwi, hW0⟩ := with_index_enumr (ms := rweMs) (k := k + 6) (b := d) (off := 1) (c := c)
      (st := { S0 with heap := H2 }) rweMs_free (rweMs_nodef _ (by simp))
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each") = "Enumerator#each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let w := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    have hH3 : H2 ++ [HeapObj.fields fs3] = H3 := rfl
    simp -implicitDefEqProofs only [show List.length H2 = w from rfl, hH3]
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA.obj
    have hchain2 : RevChainS H2 (.range lo hi false) (rangeVals lo hi false) 1 d :=
      ⟨fs2, n0, by simp [d, H1, n0], hf2, hr2, hm2, fsA, fieldsGet_append_list hfA _, hrA, hmA, rfl⟩
    have hchain : RevChainS H3 _ _ 1 d := hchain2.append [.fields fs3]
    let J : Nat → St → Prop := fun i s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := revChainS_wi_each_stopsE (W := fun _ => False) (k := k) (o := 1) (a := w)
      (h := H3) (L := H3.length) rweMs_free (rweMs_nodef _ (by simp)) (rweMs_nodef _ (by simp))
      (rweMs_nodef _ (by simp)) hchain
      (fun _ h => h.elim) (Nat.le_refl _) (fun _ _ h => h)
      (by simpa [hL] using hfuel) (by simpa [hL] using hmode)
      (fun j hj => (hfit j (by simpa [hL] using hj)).1)
      Y { env := Et 0, out := st.out, heap := H3, frames := Et 0 :: st.frames } J Q hW0.wiRecv rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiK, ho, hfr⟩ _ hR
        obtain ⟨hi', rfl⟩ := hR
        rw [RevWiRaise.revIter1_range_get, hL]
        have hiL : i < L := by simpa [hL] using hil
        let Ex : Env := ((Et i).set "x" (.int (lo + ((L - 1 - i : Nat) : Int)))).set "i" (.int (1 + i))
        have hbind : bindParams (Et i) ["x", "i"]
            (yieldArgs ["x", "i"] [Value.int (lo + ((L - 1 - i : Nat) : Int)), .int (1 + i)] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int (lo + ((L - 1 - i : Nat) : Int)) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int (1 + i) := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (RevWiRaise.rrsumTo lo L i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        by_cases hgt : 1 + (i : Int) > m
        · -- 添字が m を越えた: IndexError で抜ける
          have hiK' : i = K := by omega
          right; right
          simp -implicitDefEqProofs only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["x", "i"] Ex :: st.frames = Et K :: st.frames
          rw [← hiK']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiK' : i + 1 ≤ K := by omega
          obtain ⟨-, hfm, -⟩ := hfit i (by omega)
          obtain ⟨-, -, hfs⟩ := hfit (i + 1) (by omega)
          simp -implicitDefEqProofs only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp -implicitDefEqProofs only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_⟩
          show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, RevWiRaise.rrsumTo])
    simp -implicitDefEqProofs only [rangeVals_length, hL] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLK, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hKL, ho, hfr⟩
    · have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      simp [rescueO, bindO, Et, Env.lookup, List.lookup, Nat.min_eq_left hLK]
    · have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun
      erw [hcb]
      simp -implicitDefEqProofs only [excFix_exc, popFrameSt, hfr, rescueO, WiEachStops.indexError_catches]
      refine ⟨{ s' with env := Et K, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup, Nat.min_eq_right (Nat.le_of_lt hKL)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RevWiEachRaise.«range_rev_weach») rfl rfl hb, ho⟩

end SpinelSem.Specs.RevWiEachRaise
