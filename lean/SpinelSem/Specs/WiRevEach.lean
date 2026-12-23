import SpinelSem.SpecSupport
import SpinelSem.FromRuby.WiRevEach
import SpinelSem.WiRevEachLemmas
import SpinelSem.Specs.WiEachStops

/-!
# tests/programs/rev_wi_rev_each.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`WiRevEach.Code.<メソッド名>`）と、
それが評価器と一致すること（`WiRevEach.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/WiRevEach.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.WiRevEach

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/rev_wi_rev_each.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel WiRevEach.program =
      { stdout := "46\n41\n0\n0\n16\n14\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- rev_wi_rev_each.rb のメソッド表。 -/
def wreMs : Methods := [WiRevEach.«wi_rev_down»]

theorem wreMs_free : EnumrFree wreMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem wreMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#with_index", "Enumerator#with_index&", "Enumerator#reverse_each&"]) : NoDef wreMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### `with_index(1)` の Enumerator を `reverse_each` で後ろから回し、添字が下限を下回ったら例外で抜ける

`wi_rev_down(xs, m)` は `xs.each.with_index(1).reverse_each { |x, i| raise IndexError if i < m; t += x * i }` を
`rescue IndexError` で囲む。配列の長さを `L` とすると、`i` 回目（0 から）のブロックは組 `[xs[L - 1 - i], L - i]` を受ける
（`arr_wi_reverse_each_stopsE`）。`L - i ≥ m` なら `t` に `xs[L - 1 - i] * (L - i)` を足し、そうでなければ IndexError で抜ける。
不変条件は「`t` は `rwsum xs i`、`i ≤ K`」（`K = (L + 1 - m).toNat` は足す回数の上限）。
-/

/-- 後ろから添字つきで足した和 `Σ_{j < i} xs[L - 1 - j] * (L - j)`（`L` は `xs` の長さ）。 -/
def rwsum (xs : List Int) : Nat → Int
  | 0 => 0
  | i + 1 => rwsum xs i + xs.getD (xs.length - 1 - i) 0 * ((xs.length - i : Nat) : Int)

/-- **`wi_rev_down` の仕様**: 番地 `pa` の配列 `xs`（要素の数 `L`）について、`wi_rev_down(xs, m)` は、後ろから
`min L (L + 1 - m).toNat` 個の要素に添字（1 から数えた位置）を掛けた和を返す（添字が `m` 以上の要素の和）。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）、添字と積と途中の和が
整数のモードに収まること。 -/
theorem wi_rev_down_call (k pa : Nat) (xs : List Int) (m : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (1 + j) ∧
      Fits c.mode (xs.getD (xs.length - 1 - j) 0 * ((xs.length - j : Nat) : Int)) ∧ Fits c.mode (rwsum xs j)) :
    ∃ st', table wreMs (k + 7) "wi_rev_down" [.ref "Array" pa, .int m] c st =
      (.ok (.int (rwsum xs (min xs.length ((xs.length : Int) + 1 - m).toNat))), st') ∧ st'.out = st.out := by
  let L := xs.length
  let K := ((L : Int) + 1 - m).toNat
  let ys : List Value := xs.map .int
  have hyl : ys.length = L := by simp [ys, L]
  have hpa : pa < st.heap.length := arrGet_lt ha
  let T := table wreMs (k + 6)
  have hb : ∃ S2, denote T WiRevEach.«wi_rev_down».body c
        { st with env := ["xs", "m"].zip [Value.ref "Array" pa, .int m] } =
        (.ok (.int (rwsum xs (min L K))), S2) ∧ S2.out = st.out := by
    rw [WiRevEach.Code.«wi_rev_down_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("m", Value.int m)]
    let Et : Nat → Env := fun j => [("t", .int (rwsum xs j)), ("xs", Value.ref "Array" pa), ("m", Value.int m)]
    simp only [WiRevEach.Code.«wi_rev_down», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : E0.set "t" (Value.int 0) = Et 0 := by simp [Et, E0, Env.set, rwsum]
    simp only [List.zip, List.zipWith]
    simp only [show ([("xs", Value.ref "Array" pa), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    have hxs : (Et 0).lookup "xs" = .ref "Array" pa := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hxs, bindO_ok]
    obtain ⟨fs1, heach, hA⟩ := arr_each_enumr (ms := wreMs) (k := k + 4) (b := pa) (c := c)
      (st := { st with env := Et 0 }) wreMs_free
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp only [lit_run h1, bindO_ok]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := wreMs) (k := k + 4) (b := n0) (off := 1) (c := c)
      (st := { st with env := Et 0, heap := H1 }) wreMs_free (wreMs_nodef _ (by simp))
    erw [hwi]
    simp only [bindO_ok]
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reverse_each") = "Enumerator#reverse_each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hH2a : arrGet H2 pa = some ys := arrGet_append_list (arrGet_append_list ha _) _
    obtain ⟨r, s', hrun, hcase⟩ := arr_wi_reverse_each_stopsE (W := fun _ => False) (k := k + 1) (a := w) (b := n0)
      (p := pa) (L := H2.length) (o := 1) (h := H2) wreMs_free (wreMs_nodef _ (by simp)) (wreMs_nodef _ (by simp))
      (fun _ h => h.elim) (Nat.le_refl _) (hW0.wiRecv) ⟨fsA, fieldsGet_append_list hfA _, hrA, hmA⟩ hH2a (by rw [hyl]; exact hfuel)
      (by rw [hyl]; exact hmode) (fun j hj => (hfit j (by rw [hyl] at hj; exact hj)).1)
      Y { env := Et 0, out := st.out, heap := H2, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiK, ho, hfr⟩ _ hR
        obtain ⟨hi, hi', q, rfl, -, hqg⟩ := hR
        rw [hyl] at hil hi'
        have hj : L - 1 - i < xs.length := by simp only [L] at hil ⊢; omega
        have hyi : ys[L - 1 - i]'(by rw [hyl]; omega) = .int (xs.getD (L - 1 - i) 0) := by
          simp [ys, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        have hix : (1 : Int) + ((L - 1 - i : Nat) : Int) = ((L - i : Nat) : Int) := by omega
        simp only [hyl, hyi, hix] at hqg
        let Ex : Env := ((Et i).set "x" (.int (xs.getD (L - 1 - i) 0))).set "i" (.int ((L - i : Nat) : Int))
        have hbind : bindParams (Et i) ["x", "i"] (yieldArgs ["x", "i"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, hqg, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int (xs.getD (L - 1 - i) 0) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int ((L - i : Nat) : Int) := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (rwsum xs i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
        simp only [liftE, bindO_ok]
        by_cases hlt' : ((L - i : Nat) : Int) < m
        · -- 添字が m を下回った: IndexError で抜ける
          have hiK' : i = K := by simp only [K] at hiK ⊢; omega
          right; right
          simp only [decide_eq_true hlt', Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by simp only [K, L] at hiK' hil ⊢; omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["x", "i"] Ex :: st.frames = Et K :: st.frames
          rw [← hiK']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiK' : i + 1 ≤ K := by simp only [K] at hiK ⊢; omega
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
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, rwsum, L])
    rw [hyl] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLK, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hKL, ho, hfr⟩
    · -- 回し切った: t は rwsum xs L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      simp [rescueO, bindO, Et, Env.lookup, List.lookup, Nat.min_eq_left hLK]
    · -- K 回目で IndexError: t は rwsum xs K
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO, Specs.WiEachStops.indexError_catches]
      refine ⟨{ s' with env := Et K, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup, Nat.min_eq_right (Nat.le_of_lt hKL)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := WiRevEach.«wi_rev_down») rfl rfl hb, ho⟩

end SpinelSem.Specs.WiRevEach
