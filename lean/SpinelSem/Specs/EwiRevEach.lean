import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EwiRevEach
import SpinelSem.EwiRevEachLemmas

/-!
# tests/programs/ewi_rev_each.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EwiRevEach.Code.<メソッド名>`）と、
それが評価器と一致すること（`EwiRevEach.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EwiRevEach.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EwiRevEach

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ewi_rev_each.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EwiRevEach.program =
      { stdout := "4\n4\n-1\n-1\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- ewi_rev_each.rb のメソッド表。 -/
def ereMs : Methods := [EwiRevEach.«ewi_last_over»]

theorem ereMs_free : EnumrFree ereMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ereMs_nodef (f : String)
    (hf : f ∈ ["Array#each_with_index", "Enumerator#reverse_each&"]) : NoDef ereMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### `each_with_index` の Enumerator を `reverse_each` で後ろから回し、見つけたら `break` で抜ける

`ewi_last_over(xs, m)` は `xs.each_with_index.reverse_each { |x, i| if x > m; r = i; break; end }` で、`m` を超える最後の要素の
位置を探す。配列の長さを `L` とすると、`i` 回目（0 から）のブロックは組 `[xs[L - 1 - i], L - 1 - i]` を受ける
（`arr_ewi_reverse_each_stopsE`）。不変条件は「`r` は -1 のままで、答えは位置 `L - i` より前だけを見た答えに等しい」。
-/

/-- 位置 `n` より前（`xs[0]`〜`xs[n - 1]`）で `m` を超える最後の要素の位置。なければ -1。 -/
def lastOverBelow (xs : List Int) (m : Int) : Nat → Int
  | 0 => -1
  | j + 1 => if xs.getD j 0 > m then j else lastOverBelow xs m j

/-- `m` を超える最後の要素の位置。なければ -1。 -/
def lastOver (xs : List Int) (m : Int) : Int := lastOverBelow xs m xs.length

/-- **`ewi_last_over` の仕様**: 番地 `pa` の配列 `xs` について、`ewi_last_over(xs, m)` は `m` を超える最後の要素の位置を返す
（なければ -1）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem ewi_last_over_call (k pa : Nat) (xs : List Int) (m : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807) :
    ∃ st', table ereMs (k + 7) "ewi_last_over" [.ref "Array" pa, .int m] c st =
      (.ok (.int (lastOver xs m)), st') ∧ st'.out = st.out := by
  let L := xs.length
  let ys : List Value := xs.map .int
  have hyl : ys.length = L := by simp [ys, L]
  let T := table ereMs (k + 6)
  have hb : ∃ S2, denote T EwiRevEach.«ewi_last_over».body c
        { st with env := ["xs", "m"].zip [Value.ref "Array" pa, .int m] } =
        (.ok (.int (lastOver xs m)), S2) ∧ S2.out = st.out := by
    rw [EwiRevEach.Code.«ewi_last_over_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("m", Value.int m)]
    let Er : Int → Env := fun r => [("r", .int r), ("xs", Value.ref "Array" pa), ("m", Value.int m)]
    simp only [EwiRevEach.Code.«ewi_last_over», RubyM.bind_run]
    have hm1 : Fits c.mode (-1) := fits_of_le (by decide) (by decide)
    simp only [lit_run hm1, bindO_ok, assign_run]
    have hEr0 : E0.set "r" (Value.int (-1)) = Er (-1) := by simp [Er, E0, Env.set]
    simp only [List.zip, List.zipWith]
    simp only [show ([("xs", Value.ref "Array" pa), ("m", Value.int m)] : Env) = E0 from rfl, hEr0]
    have hxs : (Er (-1)).lookup "xs" = .ref "Array" pa := by simp [Er, Env.lookup, List.lookup]
    simp only [var_run, hxs, bindO_ok]
    obtain ⟨fs1, hewi, hE⟩ := arr_each_with_index_enumr (ms := ereMs) (k := k + 4) (b := pa) (c := c)
      (st := { st with env := Er (-1) }) ereMs_free (ereMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reverse_each") = "Enumerator#reverse_each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ L ∧ lastOver xs m = lastOverBelow xs m (L - i) ∧
      s.out = st.out ∧ s.frames = Er (-1) :: st.frames
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧
      s.out = st.out ∧ s.frames = Er (lastOver xs m) :: st.frames
    have hH1a : arrGet H1 pa = some ys := arrGet_append_list ha _
    obtain ⟨r, s', hrun, hcase⟩ := arr_ewi_reverse_each_stopsE (W := fun _ => False) (k := k + 3) (a := n0) (b := pa)
      (L := H1.length) (h := H1) ereMs_free (ereMs_nodef _ (by simp))
      (fun _ h => h.elim) (Nat.le_refl _) hE.obj hH1a (by rw [hyl]; exact hfuel) (by rw [hyl]; exact hmode)
      Y { env := Er (-1), out := st.out, heap := H1, frames := Er (-1) :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, by simp [lastOver, L], rfl, rfl⟩
      (by
        intro i hil s v ⟨hiL, hlast, ho, hfr⟩ _ hR
        obtain ⟨hi, q, rfl, -, hj', hqg⟩ := hR
        rw [hyl] at hil hi hj'
        have hj : L - 1 - i < xs.length := by simp only [L] at hil ⊢; omega
        have hyi : ys[L - 1 - i]'(by rw [hyl]; omega) = .int (xs.getD (L - 1 - i) 0) := by
          simp [ys, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        simp only [hyl, hyi] at hqg
        let Ex : Env := ((Er (-1)).set "x" (.int (xs.getD (L - 1 - i) 0))).set "i" (.int ((L - 1 - i : Nat) : Int))
        have hbind : bindParams (Er (-1)) ["x", "i"] (yieldArgs ["x", "i"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, hqg, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int (xs.getD (L - 1 - i) 0) := by simp [Ex, Er, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int ((L - 1 - i : Nat) : Int) := by simp [Ex, Er, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Er, Env.set, Env.lookup, List.lookup]
        have hLi : L - i = (L - 1 - i) + 1 := by omega
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlx, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, bindO_ok]
        by_cases hgt : xs.getD (L - 1 - i) 0 > m
        · -- m を超える要素を見つけた: r に位置を入れて break で抜ける
          have hans : lastOver xs m = ((L - 1 - i : Nat) : Int) := by
            rw [hlast, hLi]; simp only [lastOverBelow, hgt, ↓reduceIte]
          right; left
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, hli, bindO_ok,
            assign_run, breakM_run, retToO_brk, handleO_brk]
          refine ⟨_, _, _, rfl, by simp, fun _ => ⟨rfl, ho, ?_⟩⟩
          show restoreVars (Er (-1)) ["x", "i"] (Ex.set "r" _) :: st.frames = Er (lastOver xs m) :: st.frames
          rw [hans]
          simp [restoreVars, Ex, Er, Env.set, List.filter, List.lookup]
        · left
          have hans : lastOver xs m = lastOverBelow xs m (L - (i + 1)) := by
            rw [hlast, hLi, show L - (i + 1) = L - 1 - i by omega]; simp only [lastOverBelow, hgt, ↓reduceIte]
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.pure_run,
            retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, by omega, hans, ho, ?_⟩
          show restoreVars (Er (-1)) ["x", "i"] Ex :: st.frames = Er (-1) :: st.frames
          simp [restoreVars, Ex, Er, Env.set, List.filter, List.lookup])
    rw [hyl] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLL, hlast, ho, hfr⟩ | ⟨e, rfl, rfl, ho, hfr⟩
    · -- 回し切った: r は -1 のまま
      have hcb := callBlockO_ok (st := ⟨Er (-1), st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Er (-1), frames := st.frames }, ?_, ho⟩
      have : lastOver xs m = -1 := by rw [hlast, Nat.sub_self]; rfl
      simp [bindO, Er, Env.lookup, List.lookup, this]
    · -- break で抜けた: r は答え
      have hcb := callBlockO_brkOut (st := ⟨Er (-1), st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Er (lastOver xs m), frames := st.frames }, ?_, ho⟩
      simp [bindO, Er, Env.lookup, List.lookup]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EwiRevEach.«ewi_last_over») rfl rfl hb, ho⟩

end SpinelSem.Specs.EwiRevEach
