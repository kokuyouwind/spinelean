import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EwiEachStops
import SpinelSem.EwiEachStopsLemmas
import SpinelSem.Specs.WiEachStops

/-!
# tests/programs/ewi_each_stops.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EwiEachStops.Code.<メソッド名>`）と、
それが評価器と一致すること（`EwiEachStops.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EwiEachStops.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EwiEachStops

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ewi_each_stops.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EwiEachStops.program =
      { stdout := "12\n7\n0\n0\n40\n8\n0\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- ewi_each_stops.rb のメソッド表。 -/
def eesMs : Methods := [EwiEachStops.«ewi_upto», EwiEachStops.«range_ewi_upto»]

theorem eesMs_free : EnumrFree eesMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem eesMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#each&", "Array#each_with_index", "Range#each_with_index"]) : NoDef eesMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 添字が上限に達したら例外で抜ける `each_with_index` の Enumerator の `each`

`range_ewi_upto(lo, hi, m)` は `(lo..hi).each_with_index.each { |x, i| raise IndexError if i >= m; t += x * i }` を
`rescue IndexError` で囲む。`i` 回目（0 から）のブロックは `lo + i` と添字 `i` を受ける（`range_ewi_each_stopsE`）。
`i < m` なら `t` に `(lo + i) * i` を足し、そうでなければ IndexError で抜ける。不変条件は「`t` は `rsumTo lo i`、`i ≤ m.toNat`」。
Range を回し切るか（要素の数 `L ≤ m.toNat`）、`m.toNat` 回目で例外で抜けるので、`t` は `rsumTo lo (min L m.toNat)`。
配列の版 `ewi_upto(xs, m)` も同じで、`t` は `asumTo xs (min L m.toNat)`。
-/

/-- 添字つきの和 `Σ_{j < i} (lo + j) * j`。 -/
def rsumTo (lo : Int) : Nat → Int
  | 0 => 0
  | i + 1 => rsumTo lo i + (lo + i) * i

/-- **`range_ewi_upto` の仕様**: Range `lo..hi` の要素の数を `L` とすると、`range_ewi_upto(lo, hi, m)` は、最初の `min L m.toNat` 個の
要素に添字（0 から）を掛けた和を返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、積と途中の和が整数のモードに
収まること。 -/
theorem range_ewi_upto_call (k : Nat) (lo hi m : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo hi false < c.fuel)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode ((lo + j) * j) ∧ Fits c.mode (rsumTo lo j)) :
    ∃ st', table eesMs (k + 7) "range_ewi_upto" [.int lo, .int hi, .int m] c st =
      (.ok (.int (rsumTo lo (min (rangeLen lo hi false) m.toNat))), st') ∧ st'.out = st.out := by
  obtain ⟨L, hL⟩ : ∃ L, rangeLen lo hi false = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit ⊢
  let K := m.toNat
  let T := table eesMs (k + 6)
  have hb : ∃ S2, denote T EwiEachStops.«range_ewi_upto».body c
        { st with env := ["lo", "hi", "m"].zip [Value.int lo, .int hi, .int m] } =
        (.ok (.int (rsumTo lo (min L K))), S2) ∧ S2.out = st.out := by
    rw [EwiEachStops.Code.«range_ewi_upto_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)]
    let Et : Nat → Env := fun j => [("t", .int (rsumTo lo j)), ("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)]
    simp only [EwiEachStops.Code.«range_ewi_upto», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : E0.set "t" (Value.int 0) = Et 0 := by simp [Et, E0, Env.set, rsumTo]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    let S0 : St := { st with env := Et 0 }
    obtain ⟨fs1, heach, hA⟩ := range_each_with_index_enumr (ms := eesMs) (k := k + 4) (lo := lo) (up := hi) (x := false)
      (c := c) (st := S0) eesMs_free (eesMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    have hlo : (Et 0).lookup "lo" = .int lo := by simp [Et, Env.lookup, List.lookup]
    have hhi : (Et 0).lookup "hi" = .int hi := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hlo, hhi, bindO_ok, rangeM_run]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each") = "Enumerator#each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := range_ewi_each_stopsE (W := fun _ => False) (k := k + 5) (a := n0)
      (lo := lo) (up := hi) (x := false) (h := H1)
      (eesMs_nodef _ (by simp)) (by rw [hL]; exact hfuel)
      Y { env := Et 0, out := st.out, heap := H1, frames := Et 0 :: st.frames } J Q hA.obj (HeapUpd.refl _ _)
      (fun i s e h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s ⟨hiK, ho, hfr⟩ _
        rw [rangeVals_getElem]
        have hiL : i < L := by rw [← hL]; simpa using hil
        let Ex : Env := ((Et i).set "x" (.int (lo + i))).set "i" (.int i)
        have hbind : bindParams (Et i) ["x", "i"] (yieldArgs ["x", "i"] [Value.int (lo + i), .int i] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int (lo + i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int i := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (rsumTo lo i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp only [liftE, bindO_ok]
        by_cases hge : (i : Int) ≥ m
        · -- 添字が m に達した: IndexError で抜ける
          have hiK' : i = K := by omega
          right; right
          simp only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["x", "i"] Ex :: st.frames = Et K :: st.frames
          rw [← hiK']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiK' : i + 1 ≤ K := by omega
          obtain ⟨hfm, -⟩ := hfit i (by omega)
          obtain ⟨-, hfs⟩ := hfit (i + 1) (by omega)
          simp only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_⟩
          show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, rsumTo])
    have hlen : (rangeVals lo hi false).length = L := by simpa using hL
    rw [hlen] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLK, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hKL, ho, hfr⟩
    · -- Range を回し切った: t は rsumTo lo L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      simp [rescueO, bindO, Et, Env.lookup, List.lookup, Nat.min_eq_left hLK]
    · -- m.toNat 回目で IndexError: t は rsumTo lo K
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO, Specs.WiEachStops.indexError_catches]
      refine ⟨{ s' with env := Et K, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup, Nat.min_eq_right (Nat.le_of_lt hKL)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EwiEachStops.«range_ewi_upto») rfl rfl hb, ho⟩

/-- 配列の添字つきの和 `Σ_{j < i} xs[j] * j`。 -/
def asumTo (xs : List Int) : Nat → Int
  | 0 => 0
  | i + 1 => asumTo xs i + xs.getD i 0 * i

/-- **`ewi_upto` の仕様**: 番地 `pa` の配列 `xs`（要素の数 `L`）について、`ewi_upto(xs, m)` は、最初の `min L m.toNat` 個の要素に
添字（0 から）を掛けた和を返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、積と途中の和が整数のモードに
収まること。 -/
theorem ewi_upto_call (k pa : Nat) (xs : List Int) (m : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (xs.getD j 0 * j) ∧ Fits c.mode (asumTo xs j)) :
    ∃ st', table eesMs (k + 7) "ewi_upto" [.ref "Array" pa, .int m] c st =
      (.ok (.int (asumTo xs (min xs.length m.toNat))), st') ∧ st'.out = st.out := by
  obtain ⟨L, hL⟩ : ∃ L, xs.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit ⊢
  let K := m.toNat
  let T := table eesMs (k + 6)
  have hb : ∃ S2, denote T EwiEachStops.«ewi_upto».body c
        { st with env := ["xs", "m"].zip [Value.ref "Array" pa, .int m] } =
        (.ok (.int (asumTo xs (min L K))), S2) ∧ S2.out = st.out := by
    rw [EwiEachStops.Code.«ewi_upto_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("m", Value.int m)]
    let Et : Nat → Env := fun j => [("t", .int (asumTo xs j)), ("xs", Value.ref "Array" pa), ("m", Value.int m)]
    simp only [EwiEachStops.Code.«ewi_upto», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : E0.set "t" (Value.int 0) = Et 0 := by simp [Et, E0, Env.set, asumTo]
    simp only [List.zip, List.zipWith]
    simp only [show ([("xs", Value.ref "Array" pa), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    let S0 : St := { st with env := Et 0 }
    obtain ⟨fs1, heach, hA⟩ := arr_each_with_index_enumr (ms := eesMs) (k := k + 4) (b := pa)
      (c := c) (st := S0) eesMs_free (eesMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    have hxs : (Et 0).lookup "xs" = .ref "Array" pa := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hxs, bindO_ok]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each") = "Enumerator#each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := arr_ewi_each_stopsE (W := fun _ => False) (k := k + 5) (a := n0) (b := pa)
      (h := H1) (eesMs_nodef _ (by simp)) (fun h => h) (arrGet_append_list ha _) (by simpa [hL] using hfuel)
      Y { env := Et 0, out := st.out, heap := H1, frames := Et 0 :: st.frames } J Q hA.obj (HeapUpd.refl _ _)
      (fun i s e h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s ⟨hiK, ho, hfr⟩ _
        have hiL : i < L := by rw [← hL]; simpa using hil
        have hyi : (xs.map Value.int)[i] = .int (xs.getD i 0) := by
          have hi' : i < xs.length := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
        rw [hyi]
        let Ex : Env := ((Et i).set "x" (.int (xs.getD i 0))).set "i" (.int i)
        have hbind : bindParams (Et i) ["x", "i"] (yieldArgs ["x", "i"] [Value.int (xs.getD i 0), .int i] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int (xs.getD i 0) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int i := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (asumTo xs i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp only [liftE, bindO_ok]
        by_cases hge : (i : Int) ≥ m
        · -- 添字が m に達した: IndexError で抜ける
          have hiK' : i = K := by omega
          right; right
          simp only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["x", "i"] Ex :: st.frames = Et K :: st.frames
          rw [← hiK']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiK' : i + 1 ≤ K := by omega
          obtain ⟨hfm, -⟩ := hfit i (by omega)
          obtain ⟨-, hfs⟩ := hfit (i + 1) (by omega)
          simp only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_⟩
          show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, asumTo])
    have hlen : (xs.map Value.int).length = L := by simpa using hL
    rw [hlen] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLK, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hKL, ho, hfr⟩
    · -- 配列を回し切った: t は asumTo xs L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      simp [rescueO, bindO, Et, Env.lookup, List.lookup, Nat.min_eq_left hLK]
    · -- m.toNat 回目で IndexError: t は asumTo xs K
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO, Specs.WiEachStops.indexError_catches]
      refine ⟨{ s' with env := Et K, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup, Nat.min_eq_right (Nat.le_of_lt hKL)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EwiEachStops.«ewi_upto») rfl rfl hb, ho⟩

end SpinelSem.Specs.EwiEachStops
