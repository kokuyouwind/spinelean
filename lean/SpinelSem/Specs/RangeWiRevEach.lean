import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RangeWiRevEach
import SpinelSem.WiRevEachLemmas

/-!
# tests/programs/range_wi_rev_each.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RangeWiRevEach.Code.<メソッド名>`）と、
それが評価器と一致すること（`RangeWiRevEach.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RangeWiRevEach.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RangeWiRevEach

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/range_wi_rev_each.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RangeWiRevEach.program =
      { stdout := "50\n55\n0\n0\n12\n21\n25\n0\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- range_wi_rev_each.rb のメソッド表。 -/
def rwrMs : Methods := [RangeWiRevEach.«range_wi_rev», RangeWiRevEach.«times_wi_rev»]

theorem rwrMs_free : EnumrFree rwrMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem rwrMs_nodef (f : String)
    (hf : f ∈ ["Range#each", "Integer#times", "Enumerator#with_index", "Enumerator#with_index&",
      "Enumerator#reverse_each&"]) : NoDef rwrMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Range の `with_index(1)` の Enumerator を `reverse_each` で後ろから回し、下限を下回ったら `break` で抜ける

`range_wi_rev(lo, up, m)` は `(lo..up).each.with_index(1).reverse_each { |x, i| break if x < m; t += x * i }`。Range の要素の数を
`L` とすると、`i` 回目（0 から）のブロックは組 `[lo + (L - 1 - i), L - i]` を受ける（`range_wi_reverse_each_stopsE`）。
`x` が `m` 以上なら `t` に `x * (L - i)` を足し、そうでなければ `break` で抜ける。要素は後ろから小さくなっていくので、足す回数は
`K = (lo + L - m).toNat` 回（`L` を超えない）。不変条件は「`t` は `rwr lo L i`、`i ≤ K`」。
-/

/-- 後ろから添字つきで足した和 `Σ_{j < i} (lo + (L - 1 - j)) * (L - j)`。 -/
def rwr (lo : Int) (L : Nat) : Nat → Int
  | 0 => 0
  | i + 1 => rwr lo L i + (lo + ((L - 1 - i : Nat) : Int)) * ((L - i : Nat) : Int)

/-- **`range_wi_rev` の仕様**: `range_wi_rev(lo, up, m)` は、Range `lo..up`（要素の数 `L`）の要素のうち `m` 以上のもの
（後ろから `min L (lo + L - m).toNat` 個）に、1 から数えた位置を掛けた和を返す。出力は変えない。前提は、要素の数が繰り返しの上限より
小さいこと（Spinel モードでは位置が Integer に収まること）、添字と積と途中の和が整数のモードに収まること。 -/
theorem range_wi_rev_call (k : Nat) (lo up m : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo up false < c.fuel) (hmode : c.mode = .cruby ∨ rangeLen lo up false < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo up false → Fits c.mode (1 + j) ∧
      Fits c.mode ((lo + ((rangeLen lo up false - 1 - j : Nat) : Int)) * ((rangeLen lo up false - j : Nat) : Int)) ∧
      Fits c.mode (rwr lo (rangeLen lo up false) j)) :
    ∃ st', table rwrMs (k + 7) "range_wi_rev" [.int lo, .int up, .int m] c st =
      (.ok (.int (rwr lo (rangeLen lo up false) (min (rangeLen lo up false) (lo + rangeLen lo up false - m).toNat))), st') ∧
      st'.out = st.out := by
  obtain ⟨L, hL⟩ : ∃ L, rangeLen lo up false = L := ⟨_, rfl⟩
  rw [hL] at hfuel hmode hfit ⊢
  let K := (lo + L - m).toNat
  let T := table rwrMs (k + 6)
  have hb : ∃ S2, denote T RangeWiRevEach.«range_wi_rev».body c
        { st with env := ["lo", "up", "m"].zip [Value.int lo, .int up, .int m] } =
        (.ok (.int (rwr lo L (min L K))), S2) ∧ S2.out = st.out := by
    rw [RangeWiRevEach.Code.«range_wi_rev_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("m", Value.int m)]
    let Et : Nat → Env := fun j => [("t", .int (rwr lo L j)), ("lo", Value.int lo), ("up", Value.int up), ("m", Value.int m)]
    simp only [RangeWiRevEach.Code.«range_wi_rev», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : E0.set "t" (Value.int 0) = Et 0 := by simp [Et, E0, Env.set, rwr]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("up", Value.int up), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    have hlo : (Et 0).lookup "lo" = .int lo := by simp [Et, Env.lookup, List.lookup]
    have hup : (Et 0).lookup "up" = .int up := by simp [Et, Env.lookup, List.lookup]
    simp only [hlo, hup]
    rw [rangeM_run, bindO_ok]
    obtain ⟨fs1, heach, hE⟩ := range_each_enumr (ms := rwrMs) (k := k + 4) (lo := lo) (up := up) (x := false) (c := c)
      (st := { st with env := Et 0 }) rwrMs_free (rwrMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp only [lit_run h1, bindO_ok]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := rwrMs) (k := k + 4) (b := n0) (off := 1) (c := c)
      (st := { st with env := Et 0, heap := H1 }) rwrMs_free (rwrMs_nodef _ (by simp))
    erw [hwi]
    simp only [bindO_ok]
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reverse_each") = "Enumerator#reverse_each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hE.obj
    have hrl : (rangeVals lo up false).length = L := by simp [hL]
    obtain ⟨r, s', hrun, hcase⟩ := range_wi_reverse_each_stopsE (W := fun _ => False) (k := k + 1) (a := w) (b := n0)
      (L := H2.length) (o := 1) (h := H2) rwrMs_free (rwrMs_nodef _ (by simp)) (rwrMs_nodef _ (by simp))
      (fun _ h => h.elim) (Nat.le_refl _) (hW0.wiRecv) ⟨fsA, fieldsGet_append_list hfA _, hrA, hmA⟩ (by rw [hL]; exact hfuel)
      (by rw [hL]; exact hmode) (fun j hj => (hfit j (by rw [hL] at hj; exact hj)).1)
      Y { env := Et 0, out := st.out, heap := H2, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiK, ho, hfr⟩ _ hR
        obtain ⟨hi, hi', q, rfl, -, hqg⟩ := hR
        rw [hrl] at hil hi'
        simp only [hrl, rangeVals_getElem] at hqg
        have hix : (1 : Int) + ((L - 1 - i : Nat) : Int) = ((L - i : Nat) : Int) := by omega
        simp only [hix] at hqg
        let xv : Int := lo + ((L - 1 - i : Nat) : Int)
        let Ex : Env := ((Et i).set "x" (.int xv)).set "i" (.int ((L - i : Nat) : Int))
        have hbind : bindParams (Et i) ["x", "i"] (yieldArgs ["x", "i"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, hqg, bindParams, Ex, xv]
        have hlx : Ex.lookup "x" = .int xv := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int ((L - i : Nat) : Int) := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (rwr lo L i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlx, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
        simp only [liftE, bindO_ok]
        by_cases hlt' : xv < m
        · -- 下限を下回った: break で抜ける
          have hiK' : i = K := by simp only [K, xv] at hiK hlt' ⊢; omega
          right; left
          simp only [decide_eq_true hlt', Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run]
          refine ⟨_, _, _, rfl, by simp, fun _ => ⟨rfl, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["x", "i"] Ex :: st.frames = Et K :: st.frames
          rw [← hiK']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiK' : i + 1 ≤ K := by simp only [K, xv] at hiK hlt' ⊢; omega
          obtain ⟨-, hfm, -⟩ := hfit i (by omega)
          obtain ⟨-, -, hfs⟩ := hfit (i + 1) (by omega)
          simp only [decide_eq_false hlt', Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_⟩
          show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, rwr, xv])
    rw [hrl] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLK, ho, hfr⟩ | ⟨e, rfl, rfl, hKL, ho, hfr⟩
    · -- 回し切った: t は rwr lo L L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      simp [bindO, Et, Env.lookup, List.lookup, Nat.min_eq_left hLK]
    · -- K 回目で break: t は rwr lo L K
      have hcb := callBlockO_brkOut (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et K, frames := st.frames }, ?_, ho⟩
      simp [bindO, Et, Env.lookup, List.lookup, Nat.min_eq_right (Nat.le_of_lt hKL)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeWiRevEach.«range_wi_rev») rfl rfl hb, ho⟩

/-!
### `n.times` の `with_index(1)` の Enumerator を `reverse_each` で後ろから回し、下限を下回ったら `break` で抜ける

`times_wi_rev(n, m)` は `n.times.with_index(1).reverse_each { |x, i| break if x < m; t += x + i }`。`L = n.toNat` とすると、
`i` 回目（0 から）のブロックは組 `[L - 1 - i, L - i]` を受ける（`times_wi_reverse_each_stopsE`）。足す回数は `K = (L - m).toNat` 回
（`L` を超えない）。
-/

/-- 後ろから添字つきで足した和 `Σ_{j < i} ((L - 1 - j) + (L - j))`。 -/
def twr (L : Nat) : Nat → Int
  | 0 => 0
  | i + 1 => twr L i + (((L - 1 - i : Nat) : Int) + ((L - i : Nat) : Int))

/-- **`times_wi_rev` の仕様**: `times_wi_rev(n, m)` は、`0...n` の要素のうち `m` 以上のもの（後ろから `min L (L - m).toNat` 個、
`L = n.toNat`）に、1 から数えた位置を足した和を返す。出力は変えない。前提は、回数が繰り返しの上限より小さいこと（Spinel モードでは
位置が Integer に収まること）、添字と途中の和が整数のモードに収まること。 -/
theorem times_wi_rev_call (k : Nat) (n m : Int) (c : Ctx) (st : St)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ n.toNat → Fits c.mode (1 + j) ∧
      Fits c.mode (((n.toNat - 1 - j : Nat) : Int) + ((n.toNat - j : Nat) : Int)) ∧ Fits c.mode (twr n.toNat j)) :
    ∃ st', table rwrMs (k + 7) "times_wi_rev" [.int n, .int m] c st =
      (.ok (.int (twr n.toNat (min n.toNat ((n.toNat : Int) - m).toNat))), st') ∧ st'.out = st.out := by
  obtain ⟨L, hL⟩ : ∃ L, n.toNat = L := ⟨_, rfl⟩
  rw [hL] at hfuel hmode hfit ⊢
  let K := ((L : Int) - m).toNat
  let T := table rwrMs (k + 6)
  have hb : ∃ S2, denote T RangeWiRevEach.«times_wi_rev».body c
        { st with env := ["n", "m"].zip [Value.int n, .int m] } =
        (.ok (.int (twr L (min L K))), S2) ∧ S2.out = st.out := by
    rw [RangeWiRevEach.Code.«times_wi_rev_eq»]
    let E0 : Env := [("n", Value.int n), ("m", Value.int m)]
    let Et : Nat → Env := fun j => [("t", .int (twr L j)), ("n", Value.int n), ("m", Value.int m)]
    simp only [RangeWiRevEach.Code.«times_wi_rev», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : E0.set "t" (Value.int 0) = Et 0 := by simp [Et, E0, Env.set, twr]
    simp only [List.zip, List.zipWith]
    simp only [show ([("n", Value.int n), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    have hn : (Et 0).lookup "n" = .int n := by simp [Et, Env.lookup, List.lookup]
    simp only [hn]
    obtain ⟨fs1, htm, hE⟩ := times_enumr (ms := rwrMs) (k := k + 4) (n := n) (c := c)
      (st := { st with env := Et 0 }) rwrMs_free (rwrMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [htm]
    simp only [bindO_ok]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp only [lit_run h1, bindO_ok]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := rwrMs) (k := k + 4) (b := n0) (off := 1) (c := c)
      (st := { st with env := Et 0, heap := H1 }) rwrMs_free (rwrMs_nodef _ (by simp))
    erw [hwi]
    simp only [bindO_ok]
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reverse_each") = "Enumerator#reverse_each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hE.obj
    have hrl : (timesVals n).length = L := by simp [hL]
    obtain ⟨r, s', hrun, hcase⟩ := times_wi_reverse_each_stopsE (W := fun _ => False) (k := k + 1) (a := w) (b := n0)
      (L := H2.length) (o := 1) (h := H2) rwrMs_free (rwrMs_nodef _ (by simp)) (rwrMs_nodef _ (by simp))
      (fun _ h => h.elim) (Nat.le_refl _) (hW0.wiRecv) (fieldsGet_append_list hfA _) hrA hmA (by rw [hrl]; exact hfuel)
      (by rw [hrl]; exact hmode) (fun j hj => (hfit j (by rw [hrl] at hj; exact hj)).1)
      Y { env := Et 0, out := st.out, heap := H2, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiK, ho, hfr⟩ _ hR
        obtain ⟨hi, hi', q, rfl, -, hqg⟩ := hR
        rw [hrl] at hil hi'
        simp only [hrl, timesVals_getElem] at hqg
        have hix : (1 : Int) + ((L - 1 - i : Nat) : Int) = ((L - i : Nat) : Int) := by omega
        simp only [hix] at hqg
        let xv : Int := ((L - 1 - i : Nat) : Int)
        let Ex : Env := ((Et i).set "x" (.int xv)).set "i" (.int ((L - i : Nat) : Int))
        have hbind : bindParams (Et i) ["x", "i"] (yieldArgs ["x", "i"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, hqg, bindParams, Ex, xv]
        have hlx : Ex.lookup "x" = .int xv := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int ((L - i : Nat) : Int) := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (twr L i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlx, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
        simp only [liftE, bindO_ok]
        by_cases hlt' : xv < m
        · -- 下限を下回った: break で抜ける
          have hiK' : i = K := by simp only [K, xv] at hiK hlt' ⊢; omega
          right; left
          simp only [decide_eq_true hlt', Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run]
          refine ⟨_, _, _, rfl, by simp, fun _ => ⟨rfl, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["x", "i"] Ex :: st.frames = Et K :: st.frames
          rw [← hiK']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiK' : i + 1 ≤ K := by simp only [K, xv] at hiK hlt' ⊢; omega
          obtain ⟨-, hfm, -⟩ := hfit i (by omega)
          obtain ⟨-, -, hfs⟩ := hfit (i + 1) (by omega)
          simp only [decide_eq_false hlt', Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfm]
          simp only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_⟩
          show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, twr, xv])
    rw [hrl] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLK, ho, hfr⟩ | ⟨e, rfl, rfl, hKL, ho, hfr⟩
    · -- 回し切った: t は twr L L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      simp [bindO, Et, Env.lookup, List.lookup, Nat.min_eq_left hLK]
    · -- K 回目で break: t は twr L K
      have hcb := callBlockO_brkOut (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et K, frames := st.frames }, ?_, ho⟩
      simp [bindO, Et, Env.lookup, List.lookup, Nat.min_eq_right (Nat.le_of_lt hKL)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeWiRevEach.«times_wi_rev») rfl rfl hb, ho⟩

end SpinelSem.Specs.RangeWiRevEach
