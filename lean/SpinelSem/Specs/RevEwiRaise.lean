import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RevEwiRaise
import SpinelSem.EwiStopsLemmas
import SpinelSem.ExcLemmas

/-!
# tests/programs/rev_ewi_raise.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RevEwiRaise.Code.<メソッド名>`）と、
それが評価器と一致すること（`RevEwiRaise.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RevEwiRaise.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RevEwiRaise

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/rev_ewi_raise.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RevEwiRaise.program =
      { stdout := "4\n20\n0\n0\n5\n14\n0\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `n.times`・Range の `each` の Enumerator（`reverse_each` で包んだものも）の `each_with_index`（例外で抜ける）

`rev_ewi_raise(lo, hi, m)` は `(lo..hi).each.reverse_each.each_with_index { |x, i| raise IndexError if i >= m; t += x * i }` を
`rescue IndexError` で囲む。`range_each_enumr`・`enumr_reverse_each_enumr` で Enumerator を作り、`each_with_index` の一般の仕様
`revChainS_each_with_index_stopsE`（`EwiStopsLemmas.lean`）を一番内側が Range の `RevChainS` で使う。`times_ewi_raise(n, m)` は
`n.times.each_with_index { ... }` の同じ形で、`revSrc_each_with_index_stopsE` を使う。`i` 回目（0 から）のブロックは値の列の `i` 番目と
添字 `i` を受け、`i ≥ m` なら IndexError で抜ける。不変条件は「`t` は `ewiSumTo ws i`、`i ≤ m.toNat`」。
-/

/-- rev_ewi_raise.rb のメソッド表。 -/
def rerMs : Methods := [RevEwiRaise.«rev_ewi_raise», RevEwiRaise.«times_ewi_raise»]

theorem rerMs_free : EnumrFree rerMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem rerMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#each_with_index&", "Enumerator#reverse_each&", "Enumerator#reverse_each", "Range#each",
      "Integer#times"]) : NoDef rerMs f := by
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

/-- `lo..hi` の要素を後ろから並べた整数の列。 -/
def revRange (lo hi : Int) : List Int := ((List.range (rangeLen lo hi false)).map (fun j : Nat => lo + j)).reverse

theorem revIter_rangeVals (lo hi : Int) : revIter 1 (rangeVals lo hi false) = (revRange lo hi).map Value.int := by
  simp [revIter, revRange, rangeVals, List.map_reverse, Function.comp_def]

/-- `0, 1, …, n - 1` の整数の列。 -/
def natsTo (n : Int) : List Int := (List.range n.toNat).map (fun j : Nat => (j : Int))

theorem timesVals_natsTo (n : Int) : timesVals n = (natsTo n).map Value.int := by
  simp [timesVals, natsTo, Function.comp_def]

/-- `rev_ewi_raise`・`times_ewi_raise` のブロックの環境（`t` までの和が `ewiSumTo ws j`）。 -/
abbrev rerEnv (ws : List Int) (x y : String) (vx vy : Value) (j : Nat) : Env :=
  [("t", .int (ewiSumTo ws j)), (x, vx), (y, vy)]

/-- **`rev_ewi_raise` の仕様**: Range `lo..hi` の要素を後ろから並べた列を `ws`（長さ `L`）とすると、`rev_ewi_raise(lo, hi, m)` は
`ws` の先頭 `min L m.toNat` 個に添字（0 から）を掛けた和を返す。`m.toNat` 個目で IndexError で抜け、`rescue` に来る。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より小さいこと）、積と途中の和が整数のモードに
収まること。 -/
theorem rev_ewi_raise_call (k : Nat) (lo hi m : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo hi false < c.fuel) (hmode : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807)
    (hfit : ∀ j, j < rangeLen lo hi false →
      Fits c.mode ((revRange lo hi).getD j 0 * j) ∧ Fits c.mode (ewiSumTo (revRange lo hi) (j + 1))) :
    ∃ st', table rerMs (k + 8) "rev_ewi_raise" [.int lo, .int hi, .int m] c st =
      (.ok (.int (ewiSumTo (revRange lo hi) (min (rangeLen lo hi false) m.toNat))), st') ∧ st'.out = st.out := by
  let ws := revRange lo hi
  let L := rangeLen lo hi false
  let K := m.toNat
  have hwl : ws.length = L := by simp [ws, L, revRange]
  have hb : ∃ S2, denote (table rerMs (k + 7)) RevEwiRaise.«rev_ewi_raise».body c
        { st with env := ["lo", "hi", "m"].zip [Value.int lo, .int hi, .int m] } =
        (.ok (.int (ewiSumTo ws (min L K))), S2) ∧ S2.out = st.out := by
    rw [RevEwiRaise.Code.«rev_ewi_raise_eq»]
    let Et : Nat → Env := fun j => [("t", .int (ewiSumTo ws j)), ("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)]
    simp only [RevEwiRaise.Code.«rev_ewi_raise», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)] : Env) "t" (Value.int 0) = Et 0 := by
      simp [Et, Env.set, ewiSumTo]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have hlo : (Et 0).lookup "lo" = .int lo := by simp [Et, Env.lookup, List.lookup]
    have hhi : (Et 0).lookup "hi" = .int hi := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hlo, hhi, bindO_ok, rangeM_run]
    obtain ⟨fs1, heach, hA⟩ := range_each_enumr (ms := rerMs) (k := k + 5) (lo := lo) (up := hi) (x := false) (c := c)
      (st := S0) rerMs_free (rerMs_nodef _ (by simp))
    erw [heach]
    simp only [bindO_ok]
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hrev, hf2, hr2, hm2, -⟩ := enumr_reverse_each_enumr (ms := rerMs) (k := k + 5) (b := n0) (c := c)
      (st := { S0 with heap := H1 }) rerMs_free (rerMs_nodef _ (by simp))
    erw [hrev]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each_with_index") = "Enumerator#each_with_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let d := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    have hH2 : H1 ++ [HeapObj.fields fs2] = H2 := rfl
    simp only [show List.length H1 = d from rfl, hH2]
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hchain : RevChainS H2 (.range lo hi false) (rangeVals lo hi false) 1 d :=
      ⟨fs2, n0, by simp [d, H1, n0], hf2, hr2, hm2, fsA, fieldsGet_append_list hfA _, hrA, hmA, rfl⟩
    let J : Nat → St → Prop := fun i s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := revChainS_each_with_index_stopsE (W := fun _ => False) (k := k) (L := H2.length)
      rerMs_free (rerMs_nodef _ (by simp)) (rerMs_nodef _ (by simp)) hchain (fun _ h => h.elim) (Nat.le_refl _)
      (fun _ _ h => h) (by simpa using hfuel) (by simpa using hmode)
      Y { env := Et 0, out := st.out, heap := H2, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiK, ho, hfr⟩ _ hR
        obtain ⟨hi', rfl⟩ := hR
        have hiL : i < ws.length := by simpa [hwl, L] using hil
        have hv : (revIter 1 (rangeVals lo hi false))[i] = .int ws[i] := by
          simp only [revIter_rangeVals, List.getElem_map]; rfl
        rw [hv]
        let Ex : Env := ((Et i).set "x" (.int ws[i])).set "i" (.int i)
        have hbind : bindParams (Et i) ["x", "i"] (yieldArgs ["x", "i"] [Value.int ws[i], .int i] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int ws[i] := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int i := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (ewiSumTo ws i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp only [liftE, bindO_ok]
        by_cases hge : (i : Int) ≥ m
        · -- 添字が m に届いた: IndexError で抜ける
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
          obtain ⟨hfm, hfs⟩ := hfit i (by omega)
          have hgd : ws.getD i 0 = ws[i] := by simp [List.getD_eq_getElem?_getD, hiL]
          rw [show revRange lo hi = ws from rfl, hgd] at hfm
          simp only [show revRange lo hi = ws from rfl, ewiSumTo, hgd] at hfs
          simp only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_⟩
          show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, ewiSumTo, hiL])
    simp only [rangeVals_length] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLK, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hKL, ho, hfr⟩
    · -- 回し切った: t は ewiSumTo ws L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      have hm : min L K = L := Nat.min_eq_left hLK
      simp [rescueO, bindO, Et, Env.lookup, List.lookup, hm, L]
    · -- m.toNat 回目で IndexError: t は ewiSumTo ws K
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO, indexError_catches]
      refine ⟨{ s' with env := Et K, frames := st.frames }, ?_, ho⟩
      have hm : min L K = K := Nat.min_eq_right (Nat.le_of_lt hKL)
      simp [bindO, pickM, Et, Env.lookup, List.lookup, hm]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RevEwiRaise.«rev_ewi_raise») rfl rfl hb, ho⟩

/-- **`times_ewi_raise` の仕様**: `times_ewi_raise(n, m)` は、`0, 1, …, n - 1` の先頭 `min n.toNat m.toNat` 個に添字（0 から）を
掛けた和（値と添字は同じなので `Σ_{i < min n m} i * i`）を返す。`m.toNat` 個目で IndexError で抜け、`rescue` に来る。出力は変えない。
前提は、`n` が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より小さいこと）、積と途中の和が整数のモードに収まること。 -/
theorem times_ewi_raise_call (k : Nat) (n m : Int) (c : Ctx) (st : St)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807)
    (hfit : ∀ j, j < n.toNat → Fits c.mode ((j : Int) * j) ∧ Fits c.mode (ewiSumTo (natsTo n) (j + 1))) :
    ∃ st', table rerMs (k + 7) "times_ewi_raise" [.int n, .int m] c st =
      (.ok (.int (ewiSumTo (natsTo n) (min n.toNat m.toNat))), st') ∧ st'.out = st.out := by
  let ws := natsTo n
  let L := n.toNat
  let K := m.toNat
  have hwl : ws.length = L := by simp [ws, L, natsTo]
  have hb : ∃ S2, denote (table rerMs (k + 6)) RevEwiRaise.«times_ewi_raise».body c
        { st with env := ["n", "m"].zip [Value.int n, .int m] } =
        (.ok (.int (ewiSumTo ws (min L K))), S2) ∧ S2.out = st.out := by
    rw [RevEwiRaise.Code.«times_ewi_raise_eq»]
    let Et : Nat → Env := fun j => [("t", .int (ewiSumTo ws j)), ("n", Value.int n), ("m", Value.int m)]
    simp only [RevEwiRaise.Code.«times_ewi_raise», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("n", Value.int n), ("m", Value.int m)] : Env) "t" (Value.int 0) = Et 0 := by
      simp [Et, Env.set, ewiSumTo]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have hn : (Et 0).lookup "n" = .int n := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hn, bindO_ok]
    obtain ⟨fs1, htimes, hA⟩ := times_enumr (ms := rerMs) (k := k + 4) (n := n) (c := c)
      (st := S0) rerMs_free (rerMs_nodef _ (by simp))
    erw [htimes]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each_with_index") = "Enumerator#each_with_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let d := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    have hH1 : S0.heap ++ [HeapObj.fields fs1] = H1 := rfl
    simp only [show List.length S0.heap = d from rfl, hH1]
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hsrc : RevSrc.Holds H1 (.times n) d (timesVals n) := ⟨fsA, hfA, hrA, hmA, rfl⟩
    let J : Nat → St → Prop := fun i s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := revSrc_each_with_index_stopsE (W := fun _ => False) (k := k + 1)
      rerMs_free (rerMs_nodef _ (by simp)) hsrc (fun _ h => h.elim) (by simpa using hfuel) (by simpa using hmode)
      Y { env := Et 0, out := st.out, heap := H1, frames := Et 0 :: st.frames } J Q (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiK, ho, hfr⟩ _ hR
        obtain ⟨hi', rfl⟩ := hR
        have hiL : i < L := by simpa [L] using hil
        rw [timesVals_getElem]
        have hwi0 : ws[i]? = some (i : Int) := by simp [ws, natsTo]; exact ⟨i, List.getElem?_range hiL, rfl⟩
        have hwi : ws.getD i 0 = i := by simp [List.getD_eq_getElem?_getD, hwi0]
        let Ex : Env := ((Et i).set "x" (.int i)).set "i" (.int i)
        have hbind : bindParams (Et i) ["x", "i"] (yieldArgs ["x", "i"] [Value.int i, .int i] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int i := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int i := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (ewiSumTo ws i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp only [liftE, bindO_ok]
        by_cases hge : (i : Int) ≥ m
        · -- 添字が m に届いた: IndexError で抜ける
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
          obtain ⟨hfm, hfs⟩ := hfit i hiL
          simp only [show natsTo n = ws from rfl, ewiSumTo, hwi] at hfs
          simp only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_⟩
          show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, ewiSumTo, hwi0])
    simp only [timesVals_length] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLK, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hKL, ho, hfr⟩
    · -- 回し切った: t は ewiSumTo ws L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      have hm : min L K = L := Nat.min_eq_left hLK
      simp [rescueO, bindO, Et, Env.lookup, List.lookup, hm, L]
    · -- m.toNat 回目で IndexError: t は ewiSumTo ws K
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO, indexError_catches]
      refine ⟨{ s' with env := Et K, frames := st.frames }, ?_, ho⟩
      have hm : min L K = K := Nat.min_eq_right (Nat.le_of_lt hKL)
      simp [bindO, pickM, Et, Env.lookup, List.lookup, hm]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RevEwiRaise.«times_ewi_raise») rfl rfl hb, ho⟩

end SpinelSem.Specs.RevEwiRaise
