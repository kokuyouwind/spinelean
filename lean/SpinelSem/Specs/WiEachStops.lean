import SpinelSem.SpecSupport
import SpinelSem.FromRuby.WiEachStops
import SpinelSem.WiEachStopsLemmas
import SpinelSem.ExcLemmas

/-!
# tests/programs/wi_each_stops.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`WiEachStops.Code.<メソッド名>`）と、
それが評価器と一致すること（`WiEachStops.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/WiEachStops.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.WiEachStops

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/wi_each_stops.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel WiEachStops.program =
      { stdout := "55\n14\n0\n0\n21\n16\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- wi_each_stops.rb のメソッド表。 -/
def wesMs : Methods := [WiEachStops.«wsum_upto», WiEachStops.«arr_wsum_upto»]

theorem wesMs_free : EnumrFree wesMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem wesMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#each&", "Enumerator#%with_index_each&", "Enumerator#%each_pack&", "Enumerator#with_index",
      "Range#each"]) : NoDef wesMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `rescue IndexError` は IndexError を捕まえる（ヒープによらない）。 -/
theorem indexError_catches (heap : Heap) :
    rescueSelect heap "IndexError" [{ classes := ["IndexError"], var := none }] = some (0, none) := by
  have hc : (classAncestors "IndexError").contains "IndexError" = true := by decide
  have hr : (reservedClassNames.contains "IndexError" || isExcClass "IndexError") = true := by decide
  have h : ∀ n, (ancestorsH heap n "IndexError").contains "IndexError" = true := by
    intro n; cases n with
    | zero => simpa [ancestorsH] using hc
    | succ n => simp only [ancestorsH, hr, ite_true]; exact hc
  have h' := h heap.length
  simp only [List.contains] at h'
  simp [rescueSelect, RescueArm.catches, classAncestorsH]
  simpa using h'

/-!
### 添字が上限を越えたら例外で抜ける `with_index(1).each`

`wsum_upto(lo, hi, m)` は `(lo..hi).each.with_index(1).each { |x, i| raise IndexError if i > m; t += x * i }` を
`rescue IndexError` で囲む。`i` 回目（0 から）のブロックは `lo + i` と添字 `1 + i` を受ける（`range_wi_each_stopsE`）。
`1 + i ≤ m` なら `t` に `(lo + i) * (1 + i)` を足し、そうでなければ IndexError で抜ける。不変条件は「`t` は `wsumTo lo i`、
`i ≤ m.toNat`」。Range を回し切るか（要素の数 `L ≤ m.toNat`）、`m.toNat` 回目で例外で抜けるので、`t` は `wsumTo lo (min L m.toNat)`。
-/

/-- 添字つきの和 `Σ_{j < i} (lo + j) * (1 + j)`。 -/
def wsumTo (lo : Int) : Nat → Int
  | 0 => 0
  | i + 1 => wsumTo lo i + (lo + i) * (1 + i)

/-- **`wsum_upto` の仕様**: Range `lo..hi` の要素の数を `L` とすると、`wsum_upto(lo, hi, m)` は、最初の `min L m.toNat` 個の要素に
添字（1 から）を掛けた和を返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、添字・積・途中の和が整数のモードに
収まること。 -/
theorem wsum_upto_call (k : Nat) (lo hi m : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo hi false < c.fuel)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false →
      Fits c.mode (1 + j) ∧ Fits c.mode ((lo + j) * (1 + j)) ∧ Fits c.mode (wsumTo lo j)) :
    ∃ st', table wesMs (k + 7) "wsum_upto" [.int lo, .int hi, .int m] c st =
      (.ok (.int (wsumTo lo (min (rangeLen lo hi false) m.toNat))), st') ∧ st'.out = st.out := by
  obtain ⟨L, hL⟩ : ∃ L, rangeLen lo hi false = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit ⊢
  let K := m.toNat
  let T := table wesMs (k + 6)
  have hb : ∃ S2, denote T WiEachStops.«wsum_upto».body c
        { st with env := ["lo", "hi", "m"].zip [Value.int lo, .int hi, .int m] } =
        (.ok (.int (wsumTo lo (min L K))), S2) ∧ S2.out = st.out := by
    rw [WiEachStops.Code.«wsum_upto_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)]
    let Et : Nat → Env := fun j => [("t", .int (wsumTo lo j)), ("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)]
    simp only [WiEachStops.Code.«wsum_upto», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : E0.set "t" (Value.int 0) = Et 0 := by simp [Et, E0, Env.set, wsumTo]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    let S0 : St := { st with env := Et 0 }
    obtain ⟨fs1, heach, hA⟩ := range_each_enumr (ms := wesMs) (k := k + 4) (lo := lo) (up := hi) (x := false) (c := c)
      (st := S0) wesMs_free (wesMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := wesMs) (k := k + 4) (b := n0) (off := 1) (c := c)
      (st := { S0 with heap := H1 }) wesMs_free (wesMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    have hwl : w = n0 + 1 := by simp [w, H1, n0]
    have hlo : (Et 0).lookup "lo" = .int lo := by simp [Et, Env.lookup, List.lookup]
    have hhi : (Et 0).lookup "hi" = .int hi := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hlo, hhi, bindO_ok, rangeM_run]
    erw [heach]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp only [bindO_ok, lit_run h1]
    erw [hwi]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each") = "Enumerator#each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    have hH2 : H1 ++ [HeapObj.fields fs2] = H2 := rfl
    simp only [show List.length H1 = w from rfl, hH2]
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hPb : EnumRecv H2 n0 (.range lo hi false) := ⟨fsA, fieldsGet_append_list hfA _, hrA, hmA⟩
    let J : Nat → St → Prop := fun i s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := range_wi_each_stopsE (W := fun _ => False) (k := k) (a := w) (b := n0) (o := 1)
      (lo := lo) (up := hi) (x := false) (h := H2)
      (wesMs_nodef _ (by simp)) (wesMs_nodef _ (by simp)) (wesMs_nodef _ (by simp)) (by rw [hL]; exact hfuel)
      (fun j hj => (hfit j (by rw [hL] at hj; exact hj)).1)
      Y { env := Et 0, out := st.out, heap := H2, frames := Et 0 :: st.frames } J Q hW0.wiRecv hPb (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiK, ho, hfr⟩ _ hR
        obtain ⟨hi', rfl⟩ := hR
        rw [rangeVals_getElem]
        have hiL : i < L := by rw [hL] at hil; exact hil
        let Ex : Env := ((Et i).set "x" (.int (lo + i))).set "i" (.int (1 + i))
        have hbind : bindParams (Et i) ["x", "i"] (yieldArgs ["x", "i"] [Value.int (lo + i), .int (1 + i)] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int (lo + i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int (1 + i) := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (wsumTo lo i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, bindO_ok]
        by_cases hgt : 1 + (i : Int) > m
        · -- 添字が m を越えた: IndexError で抜ける
          have hiK' : i = K := by omega
          right; right
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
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
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_⟩
          show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, wsumTo])
    rw [hL] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLK, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hKL, ho, hfr⟩
    · -- Range を回し切った: t は wsumTo lo L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      simp [rescueO, bindO, Et, Env.lookup, List.lookup, Nat.min_eq_left hLK]
    · -- m.toNat 回目で IndexError: t は wsumTo lo K
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO, indexError_catches]
      refine ⟨{ s' with env := Et K, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup, Nat.min_eq_right (Nat.le_of_lt hKL)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := WiEachStops.«wsum_upto») rfl rfl hb, ho⟩

end SpinelSem.Specs.WiEachStops
