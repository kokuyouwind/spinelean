import SpinelSem.SpecSupport
import SpinelSem.FromRuby.InfRangeStep
import SpinelSem.InfRangeStepLemmas
import SpinelSem.IntToFloatNonzeroLemmas
import SpinelSem.Specs.InfRangeHit

/-!
# tests/programs/inf_range_step.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`InfRangeStep.Code.<メソッド名>`）と、
それが評価器と一致すること（`InfRangeStep.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/InfRangeStep.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.InfRangeStep

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/inf_range_step.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel InfRangeStep.program =
      { stdout := "13.0\n11.0\n-2.0\n1.75\ntrue\nfalse\ntrue\nfalse\n0\n2.5\n-7.0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
`inf = 1.0 / 0` は正の無限大（`Specs.InfRangeHit.div_zero_inf`）、`ninf = -1.0 / 0` は負の無限大（`div_zero_neginf`）。
`step` の4つのメソッドは、`(a..inf).step(d)`（幅が負なら `(a..ninf).step(d)`）に、`EndlessWithIndex.float_over` と同じブロック
`{ |x| if x > lim then break x end }`（`first_under` は `<`）を渡す。値は終わりのない `a.step(nil, d)` と同じく `i * d + a`
（`fstepInfVal`。`a`・`d` は倍精度にしてから計算する）で、はじめて `lim` を越える値を返す（`range_step_inf_breaks`）。
`lim` との比べ方は正確な比較（`cmpIntFloat`）。幅が Integer のときは、倍精度にした幅が正（負）の有限の値なこと（`PosStep`・`NegStep`）を
前提にする（前提を `0 < d`・`d < 0` で書いた系は末尾の `*_call_int`。`posStep_intToFloat`・`negStep_intToFloat`）。
-/

theorem negOne_eval (m : IntMode) : evalNeg m (.float (floatLit 10 (-1))) = .ok (.float (-floatLit 10 (-1))) := by cases m <;> rfl
theorem div_zero_neginf (m : IntMode) : evalBinOp m .div (.float (-floatLit 10 (-1))) (.int 0) = .ok (.float (-Float.Model.inf)) := by cases m <;> rfl

/-!
### `first_over(a, d, lim)`・`first_over_excl(a, d, lim)` — `(a..inf).step(d)`・`(a...inf).step(d)`
-/

/-- **`first_over` の呼び出しの仕様**: `a, a + d, a + 2d, ...`（`fstepInfVal a.to_f d.to_f i`）のうち、`K` 番目がはじめて `lim` を越えるなら、
`first_over(a, d, lim)` はその値を返し、状態を変えない。前提は、`d.to_f` が正の有限の値なこと、`|a|` と `K` が倍精度で有限に
なること（`2^1024 - 2^970` より小さい）、`K` が繰り返しの上限より小さいこと。 -/
theorem first_over_call (ms : Methods) (hf : ms.find? "first_over" = some InfRangeStep.«first_over») (a d lim : Int)
    (K k : Nat) (c : Ctx) (st : St) (ha : a.natAbs < floatIntLimit) (hd : PosStep (intToFloat d))
    (hpre : ∀ i < K, cmpIntFloat lim (fstepInfVal (intToFloat a) (intToFloat d) i) ≠ some .lt)
    (hK : cmpIntFloat lim (fstepInfVal (intToFloat a) (intToFloat d) K) = some .lt)
    (hKl : K < floatIntLimit) (hfuel : K < c.fuel) :
    table ms (k + 1) "first_over" [.int a, .int d, .int lim] c st =
      (.ok (.float (fstepInfVal (intToFloat a) (intToFloat d) K)), st) := by
  obtain ⟨hinf, hz, hdir, hend⟩ := hd.facts
  let E : Env := [("inf", .float Float.Model.inf), ("a", .int a), ("d", .int d), ("lim", .int lim)]
  let S : St := { st with env := E }
  refine table_call_pure' (m := InfRangeStep.«first_over») hf rfl ?_
  rw [InfRangeStep.Code.«first_over_eq»]
  simp only [InfRangeStep.Code.«first_over», RubyM.bind_run, var_run, List.zip, floatLitM_run,
    lit_run (fits_zero' c.mode), bindO_ok, assign_run]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), Specs.InfRangeHit.div_zero_inf]
  simp only [liftE, bindO_ok]
  have hE : Env.set (List.zipWith Prod.mk InfRangeStep.«first_over».params [Value.int a, Value.int d, Value.int lim]) "inf"
      (.float Float.Model.inf) = E := by
    simp [E, Env.set, InfRangeStep.«first_over»]
  simp only [hE, show Env.lookup E "a" = .int a from rfl, show Env.lookup E "inf" = .float Float.Model.inf from rfl,
    show Env.lookup E "d" = .int d from rfl,
    rangeM_if false a _ (Specs.InfRangeHit.cmpIntFloat_inf a), bindO_ok]
  rw [sendBlock_frange (lo := .int a) (hi := .float Float.Model.inf) (f := "step") (hb := rfl)]
  generalize hB : (fun (ws : List Value) (s : St) => (blockM ["x"] ["x"] _).run ws c s) = B
  have hstep : ∀ i s', i ≤ K → s' = S →
      (i < K ∧ ∃ v s'', B [.float (fstepInfVal (intToFloat a) (intToFloat d) i)] s' = (.ok v, s'') ∧ s'' = S) ∨
      (∃ v s'', B [.float (fstepInfVal (intToFloat a) (intToFloat d) i)] s' = (.error (.brk v), s'') ∧
        (v = .float (fstepInfVal (intToFloat a) (intToFloat d) K) ∧ s''.out = st.out ∧ s''.heap = st.heap)) := by
    intro i s' hi hs'
    subst hs' hB
    by_cases hlt : i < K
    · left
      refine ⟨hlt, .nil, S, ?_, rfl⟩
      have hng := hpre i hlt
      simp [S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        gt_float_int, hng]
    · right
      have hi' : i = K := by omega
      subst hi'
      refine ⟨_, S, ?_, rfl, rfl, rfl⟩
      simp [S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        gt_float_int, hK, breakM, RubyM.throw, handleO, excO]
  rw [← hend]
  obtain ⟨v, s', h, rfl, ho, hh⟩ := range_step_inf_breaks (mode := c.mode) (blk := B) (bound := c.fuel) (st := S)
    (lo := .int a) (b := intToFloat a) (u := intToFloat d) (s := .int d) (x := false)
    (fun _ s' => s' = S) (fun v s'' => v = .float (fstepInfVal (intToFloat a) (intToFloat d) K) ∧ s''.out = st.out ∧
      s''.heap = st.heap) K rfl rfl (ofInt_isFinite_lim ha) hinf hz hdir hKl hstep hfuel rfl
  exact ⟨s', h, ho, hh⟩

/-- **`first_over_excl` の呼び出しの仕様**: 端を含まない `(a...inf)` でも `first_over` と同じ値を返す。 -/
theorem first_over_excl_call (ms : Methods) (hf : ms.find? "first_over_excl" = some InfRangeStep.«first_over_excl») (a d lim : Int)
    (K k : Nat) (c : Ctx) (st : St) (ha : a.natAbs < floatIntLimit) (hd : PosStep (intToFloat d))
    (hpre : ∀ i < K, cmpIntFloat lim (fstepInfVal (intToFloat a) (intToFloat d) i) ≠ some .lt)
    (hK : cmpIntFloat lim (fstepInfVal (intToFloat a) (intToFloat d) K) = some .lt)
    (hKl : K < floatIntLimit) (hfuel : K < c.fuel) :
    table ms (k + 1) "first_over_excl" [.int a, .int d, .int lim] c st =
      (.ok (.float (fstepInfVal (intToFloat a) (intToFloat d) K)), st) := by
  obtain ⟨hinf, hz, hdir, hend⟩ := hd.facts
  let E : Env := [("inf", .float Float.Model.inf), ("a", .int a), ("d", .int d), ("lim", .int lim)]
  let S : St := { st with env := E }
  refine table_call_pure' (m := InfRangeStep.«first_over_excl») hf rfl ?_
  rw [InfRangeStep.Code.«first_over_excl_eq»]
  simp only [InfRangeStep.Code.«first_over_excl», RubyM.bind_run, var_run, List.zip, floatLitM_run,
    lit_run (fits_zero' c.mode), bindO_ok, assign_run]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), Specs.InfRangeHit.div_zero_inf]
  simp only [liftE, bindO_ok]
  have hE : Env.set (List.zipWith Prod.mk InfRangeStep.«first_over_excl».params [Value.int a, Value.int d, Value.int lim]) "inf"
      (.float Float.Model.inf) = E := by
    simp [E, Env.set, InfRangeStep.«first_over_excl»]
  simp only [hE, show Env.lookup E "a" = .int a from rfl, show Env.lookup E "inf" = .float Float.Model.inf from rfl,
    show Env.lookup E "d" = .int d from rfl,
    rangeM_if true a _ (Specs.InfRangeHit.cmpIntFloat_inf a), bindO_ok]
  rw [sendBlock_frange (lo := .int a) (hi := .float Float.Model.inf) (x := true) (f := "step") (hb := rfl)]
  generalize hB : (fun (ws : List Value) (s : St) => (blockM ["x"] ["x"] _).run ws c s) = B
  have hstep : ∀ i s', i ≤ K → s' = S →
      (i < K ∧ ∃ v s'', B [.float (fstepInfVal (intToFloat a) (intToFloat d) i)] s' = (.ok v, s'') ∧ s'' = S) ∨
      (∃ v s'', B [.float (fstepInfVal (intToFloat a) (intToFloat d) i)] s' = (.error (.brk v), s'') ∧
        (v = .float (fstepInfVal (intToFloat a) (intToFloat d) K) ∧ s''.out = st.out ∧ s''.heap = st.heap)) := by
    intro i s' hi hs'
    subst hs' hB
    by_cases hlt : i < K
    · left
      refine ⟨hlt, .nil, S, ?_, rfl⟩
      have hng := hpre i hlt
      simp [S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        gt_float_int, hng]
    · right
      have hi' : i = K := by omega
      subst hi'
      refine ⟨_, S, ?_, rfl, rfl, rfl⟩
      simp [S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        gt_float_int, hK, breakM, RubyM.throw, handleO, excO]
  rw [← hend]
  obtain ⟨v, s', h, rfl, ho, hh⟩ := range_step_inf_breaks (mode := c.mode) (blk := B) (bound := c.fuel) (st := S)
    (lo := .int a) (b := intToFloat a) (u := intToFloat d) (s := .int d) (x := true)
    (fun _ s' => s' = S) (fun v s'' => v = .float (fstepInfVal (intToFloat a) (intToFloat d) K) ∧ s''.out = st.out ∧
      s''.heap = st.heap) K rfl rfl (ofInt_isFinite_lim ha) hinf hz hdir hKl hstep hfuel rfl
  exact ⟨s', h, ho, hh⟩

/-!
### `first_over_quarter(lim)`・`first_over_half(a, lim)` — 幅が Float の `step`
-/

/-- `0.25` と `0.5`（`first_over_quarter`・`first_over_half` の幅）と `0.5`（`first_over_quarter` の始まり）。 -/
def fQuarter : Float.Model := floatLit 25 (-2)
def fHalf : Float.Model := floatLit 5 (-1)

theorem fQuarter_facts : fQuarter.isInf = false ∧ isZero fQuarter = false ∧ StepDir fQuarter ∧
    stepInfEnd fQuarter = Float.Model.inf := by
  refine ⟨by decide +kernel, by decide +kernel, .inl ⟨by decide +kernel, by decide +kernel⟩, ?_⟩
  simp only [stepInfEnd, show Float.Model.lt fQuarter posZero = false by decide +kernel, Bool.false_eq_true, ↓reduceIte]

theorem fHalf_facts : fHalf.isInf = false ∧ isZero fHalf = false ∧ StepDir fHalf ∧
    stepInfEnd fHalf = Float.Model.inf := by
  refine ⟨by decide +kernel, by decide +kernel, .inl ⟨by decide +kernel, by decide +kernel⟩, ?_⟩
  simp only [stepInfEnd, show Float.Model.lt fHalf posZero = false by decide +kernel, Bool.false_eq_true, ↓reduceIte]


/-- **`first_over_quarter` の呼び出しの仕様**: `(0.5..inf).step(0.25)` の値 `0.5, 0.75, 1.0, ...` のうち、`K` 番目がはじめて `lim` を
越えるなら、その値を返す。 -/
theorem first_over_quarter_call (ms : Methods) (hf : ms.find? "first_over_quarter" = some InfRangeStep.«first_over_quarter»)
    (lim : Int) (K k : Nat) (c : Ctx) (st : St)
    (hpre : ∀ i < K, cmpIntFloat lim (fstepInfVal fHalf fQuarter i) ≠ some .lt)
    (hK : cmpIntFloat lim (fstepInfVal fHalf fQuarter K) = some .lt)
    (hKl : K < floatIntLimit) (hfuel : K < c.fuel) :
    table ms (k + 1) "first_over_quarter" [.int lim] c st = (.ok (.float (fstepInfVal fHalf fQuarter K)), st) := by
  obtain ⟨hinf, hz, hdir, hend⟩ := fQuarter_facts
  let E : Env := [("inf", .float Float.Model.inf), ("lim", .int lim)]
  let S : St := { st with env := E }
  refine table_call_pure' (m := InfRangeStep.«first_over_quarter») hf rfl ?_
  rw [InfRangeStep.Code.«first_over_quarter_eq»]
  simp only [InfRangeStep.Code.«first_over_quarter», RubyM.bind_run, var_run, List.zip, floatLitM_run,
    lit_run (fits_zero' c.mode), bindO_ok, assign_run]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), Specs.InfRangeHit.div_zero_inf]
  simp only [liftE, bindO_ok]
  have hE : Env.set (List.zipWith Prod.mk InfRangeStep.«first_over_quarter».params [Value.int lim]) "inf"
      (.float Float.Model.inf) = E := by
    simp [E, Env.set, InfRangeStep.«first_over_quarter»]
  simp only [hE, show Env.lookup E "inf" = .float Float.Model.inf from rfl,
    rangeM_ff false (floatLit 5 (-1)) Float.Model.inf (by decide +kernel), bindO_ok]
  rw [sendBlock_frange (lo := .float (floatLit 5 (-1))) (hi := .float Float.Model.inf) (f := "step") (hb := rfl)]
  generalize hB : (fun (ws : List Value) (s : St) => (blockM ["x"] ["x"] _).run ws c s) = B
  have hstep : ∀ i s', i ≤ K → s' = S →
      (i < K ∧ ∃ v s'', B [.float (fstepInfVal fHalf fQuarter i)] s' = (.ok v, s'') ∧ s'' = S) ∨
      (∃ v s'', B [.float (fstepInfVal fHalf fQuarter i)] s' = (.error (.brk v), s'') ∧
        (v = .float (fstepInfVal fHalf fQuarter K) ∧ s''.out = st.out ∧ s''.heap = st.heap)) := by
    intro i s' hi hs'
    subst hs' hB
    by_cases hlt : i < K
    · left
      refine ⟨hlt, .nil, S, ?_, rfl⟩
      have hng := hpre i hlt
      simp [S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        gt_float_int, hng]
    · right
      have hi' : i = K := by omega
      subst hi'
      refine ⟨_, S, ?_, rfl, rfl, rfl⟩
      simp [S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        gt_float_int, hK, breakM, RubyM.throw, handleO, excO]
  rw [← hend]
  obtain ⟨v, s', h, rfl, ho, hh⟩ := range_step_inf_breaks (mode := c.mode) (blk := B) (bound := c.fuel) (st := S)
    (lo := .float fHalf) (b := fHalf) (u := fQuarter) (s := .float fQuarter) (x := false)
    (fun _ s' => s' = S) (fun v s'' => v = .float (fstepInfVal fHalf fQuarter K) ∧ s''.out = st.out ∧
      s''.heap = st.heap) K rfl rfl (by decide +kernel) hinf hz hdir hKl hstep hfuel rfl
  exact ⟨s', h, ho, hh⟩


/-- **`first_over_half` の呼び出しの仕様**: 始まりが Integer の `(a..inf).step(0.5)` の値 `a.to_f, a.to_f + 0.5, ...` のうち、`K` 番目が
はじめて `lim` を越えるなら、その値を返す（Spinel の固定版と upstream は RangeError。下書き reports/2026-12-11-inf-range-float-step.md）。 -/
theorem first_over_half_call (ms : Methods) (hf : ms.find? "first_over_half" = some InfRangeStep.«first_over_half»)
    (a lim : Int) (K k : Nat) (c : Ctx) (st : St) (ha : a.natAbs < floatIntLimit)
    (hpre : ∀ i < K, cmpIntFloat lim (fstepInfVal (intToFloat a) fHalf i) ≠ some .lt)
    (hK : cmpIntFloat lim (fstepInfVal (intToFloat a) fHalf K) = some .lt)
    (hKl : K < floatIntLimit) (hfuel : K < c.fuel) :
    table ms (k + 1) "first_over_half" [.int a, .int lim] c st = (.ok (.float (fstepInfVal (intToFloat a) fHalf K)), st) := by
  obtain ⟨hinf, hz, hdir, hend⟩ := fHalf_facts
  let E : Env := [("inf", .float Float.Model.inf), ("a", .int a), ("lim", .int lim)]
  let S : St := { st with env := E }
  refine table_call_pure' (m := InfRangeStep.«first_over_half») hf rfl ?_
  rw [InfRangeStep.Code.«first_over_half_eq»]
  simp only [InfRangeStep.Code.«first_over_half», RubyM.bind_run, var_run, List.zip, floatLitM_run,
    lit_run (fits_zero' c.mode), bindO_ok, assign_run]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), Specs.InfRangeHit.div_zero_inf]
  simp only [liftE, bindO_ok]
  have hE : Env.set (List.zipWith Prod.mk InfRangeStep.«first_over_half».params [Value.int a, Value.int lim]) "inf"
      (.float Float.Model.inf) = E := by
    simp [E, Env.set, InfRangeStep.«first_over_half»]
  simp only [hE, show Env.lookup E "a" = .int a from rfl, show Env.lookup E "inf" = .float Float.Model.inf from rfl,
    rangeM_if false a _ (Specs.InfRangeHit.cmpIntFloat_inf a), bindO_ok]
  rw [sendBlock_frange (lo := .int a) (hi := .float Float.Model.inf) (f := "step") (hb := rfl)]
  generalize hB : (fun (ws : List Value) (s : St) => (blockM ["x"] ["x"] _).run ws c s) = B
  have hstep : ∀ i s', i ≤ K → s' = S →
      (i < K ∧ ∃ v s'', B [.float (fstepInfVal (intToFloat a) fHalf i)] s' = (.ok v, s'') ∧ s'' = S) ∨
      (∃ v s'', B [.float (fstepInfVal (intToFloat a) fHalf i)] s' = (.error (.brk v), s'') ∧
        (v = .float (fstepInfVal (intToFloat a) fHalf K) ∧ s''.out = st.out ∧ s''.heap = st.heap)) := by
    intro i s' hi hs'
    subst hs' hB
    by_cases hlt : i < K
    · left
      refine ⟨hlt, .nil, S, ?_, rfl⟩
      have hng := hpre i hlt
      simp [S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        gt_float_int, hng]
    · right
      have hi' : i = K := by omega
      subst hi'
      refine ⟨_, S, ?_, rfl, rfl, rfl⟩
      simp [S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        gt_float_int, hK, breakM, RubyM.throw, handleO, excO]
  rw [← hend]
  obtain ⟨v, s', h, rfl, ho, hh⟩ := range_step_inf_breaks (mode := c.mode) (blk := B) (bound := c.fuel) (st := S)
    (lo := .int a) (b := intToFloat a) (u := fHalf) (s := .float fHalf) (x := false)
    (fun _ s' => s' = S) (fun v s'' => v = .float (fstepInfVal (intToFloat a) fHalf K) ∧ s''.out = st.out ∧
      s''.heap = st.heap) K rfl rfl (ofInt_isFinite_lim ha) hinf hz hdir hKl hstep hfuel rfl
  exact ⟨s', h, ho, hh⟩

/-!
### `first_under(a, d, lim)` — 幅が負の `(a..ninf).step(d)`
-/

/-- **`first_under` の呼び出しの仕様**: 幅が負の `(a..ninf).step(d)` の値 `a, a + d, ...` のうち、`K` 番目がはじめて `lim` を下回るなら、
その値を返す。前提は、`d.to_f` が負の有限の値なこと（ほかは `first_over_call` と同じ）。Spinel は最初の値だけを渡して Range を返す
（下書き reports/2026-12-11-neg-inf-range-step.md）。 -/
theorem first_under_call (ms : Methods) (hf : ms.find? "first_under" = some InfRangeStep.«first_under») (a d lim : Int)
    (K k : Nat) (c : Ctx) (st : St) (ha : a.natAbs < floatIntLimit) (hd : NegStep (intToFloat d))
    (hpre : ∀ i < K, cmpIntFloat lim (fstepInfVal (intToFloat a) (intToFloat d) i) ≠ some .gt)
    (hK : cmpIntFloat lim (fstepInfVal (intToFloat a) (intToFloat d) K) = some .gt)
    (hKl : K < floatIntLimit) (hfuel : K < c.fuel) :
    table ms (k + 1) "first_under" [.int a, .int d, .int lim] c st =
      (.ok (.float (fstepInfVal (intToFloat a) (intToFloat d) K)), st) := by
  obtain ⟨hinf, hz, hdir, hend⟩ := hd.facts
  let E : Env := [("ninf", .float (-Float.Model.inf)), ("a", .int a), ("d", .int d), ("lim", .int lim)]
  let S : St := { st with env := E }
  refine table_call_pure' (m := InfRangeStep.«first_under») hf rfl ?_
  rw [InfRangeStep.Code.«first_under_eq»]
  simp only [InfRangeStep.Code.«first_under», RubyM.bind_run, var_run, List.zip, floatLitM_run,
    lit_run (fits_zero' c.mode), bindO_ok, assign_run]
  simp only [neg, negO_float, liftE, negOne_eval, bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), div_zero_neginf]
  simp only [liftE, bindO_ok]
  have hE : Env.set (List.zipWith Prod.mk InfRangeStep.«first_under».params [Value.int a, Value.int d, Value.int lim]) "ninf"
      (.float (-Float.Model.inf)) = E := by
    simp [E, Env.set, InfRangeStep.«first_under»]
  simp only [hE, show Env.lookup E "a" = .int a from rfl, show Env.lookup E "ninf" = .float (-Float.Model.inf) from rfl,
    show Env.lookup E "d" = .int d from rfl,
    rangeM_if false a (-Float.Model.inf) (by simp [cmpIntFloat, floatModel_unpack_neginf]), bindO_ok]
  rw [sendBlock_frange (lo := .int a) (hi := .float (-Float.Model.inf)) (f := "step") (hb := rfl)]
  generalize hB : (fun (ws : List Value) (s : St) => (blockM ["x"] ["x"] _).run ws c s) = B
  have hstep : ∀ i s', i ≤ K → s' = S →
      (i < K ∧ ∃ v s'', B [.float (fstepInfVal (intToFloat a) (intToFloat d) i)] s' = (.ok v, s'') ∧ s'' = S) ∨
      (∃ v s'', B [.float (fstepInfVal (intToFloat a) (intToFloat d) i)] s' = (.error (.brk v), s'') ∧
        (v = .float (fstepInfVal (intToFloat a) (intToFloat d) K) ∧ s''.out = st.out ∧ s''.heap = st.heap)) := by
    intro i s' hi hs'
    subst hs' hB
    by_cases hlt : i < K
    · left
      refine ⟨hlt, .nil, S, ?_, rfl⟩
      have hng := hpre i hlt
      simp [S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        lt_float_int, hng]
    · right
      have hi' : i = K := by omega
      subst hi'
      refine ⟨_, S, ?_, rfl, rfl, rfl⟩
      simp [S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        lt_float_int, hK, breakM, RubyM.throw, handleO, excO]
  rw [← hend]
  obtain ⟨v, s', h, rfl, ho, hh⟩ := range_step_inf_breaks (mode := c.mode) (blk := B) (bound := c.fuel) (st := S)
    (lo := .int a) (b := intToFloat a) (u := intToFloat d) (s := .int d) (x := false)
    (fun _ s' => s' = S) (fun v s'' => v = .float (fstepInfVal (intToFloat a) (intToFloat d) K) ∧ s''.out = st.out ∧
      s''.heap = st.heap) K rfl rfl (ofInt_isFinite_lim ha) hinf hz hdir hKl hstep hfuel rfl
  exact ⟨s', h, ho, hh⟩

/-!
### `neg_cover(b, x)`・`neg_include_excl(b, x)`・`neg_each_count(a)` — 端が負の無限大の Range
-/

/-- **`neg_cover` の呼び出しの仕様**: `(ninf..b).cover?(x)` は `x <= b`（始まりの負の無限大はどの Integer よりも小さい）。 -/
theorem neg_cover_call (ms : Methods) (hf : ms.find? "neg_cover" = some InfRangeStep.«neg_cover») (b x : Int) (k : Nat) (c : Ctx) (st : St) :
    table ms (k+1) "neg_cover" [.int b, .int x] c st = (.ok (.bool (decide (x ≤ b))), st) := by
  refine table_call_pure' (m := InfRangeStep.«neg_cover») hf rfl
    ⟨{ st with env := [("ninf", .float (-Float.Model.inf)), ("b", .int b), ("x", .int x)] }, ?_, rfl, rfl⟩
  rw [InfRangeStep.Code.«neg_cover_eq»]
  simp only [InfRangeStep.Code.«neg_cover», RubyM.bind_run, var_run, List.zip, floatLitM_run,
    lit_run (fits_zero' c.mode), bindO_ok, assign_run, neg, negO_float, liftE, negOne_eval]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), div_zero_neginf]
  simp only [liftE, bindO_ok]
  have hE : Env.set (List.zipWith Prod.mk InfRangeStep.«neg_cover».params [Value.int b, Value.int x]) "ninf"
      (.float (-Float.Model.inf)) = [("ninf", .float (-Float.Model.inf)), ("b", .int b), ("x", .int x)] := by
    simp [Env.set, InfRangeStep.«neg_cover»]
  simp only [hE, show Env.lookup [("ninf", Value.float (-Float.Model.inf)), ("b", .int b), ("x", .int x)] "ninf" =
      .float (-Float.Model.inf) from rfl,
    show Env.lookup [("ninf", Value.float (-Float.Model.inf)), ("b", .int b), ("x", .int x)] "b" = .int b from rfl,
    show Env.lookup [("ninf", Value.float (-Float.Model.inf)), ("b", .int b), ("x", .int x)] "x" = .int x from rfl,
    rangeM_fi false (-Float.Model.inf) b (by simp [cmpIntFloat, floatModel_unpack_neginf]), bindO_ok]
  rw [dispatch_frange (f := "cover?")]
  simp [frangeSend, frangeCover_neginf, liftE, Except.map]

/-- **`neg_include_excl` の呼び出しの仕様**: `(ninf...b).include?(x)` は `x < b`。 -/
theorem neg_include_excl_call (ms : Methods) (hf : ms.find? "neg_include_excl" = some InfRangeStep.«neg_include_excl») (b x : Int) (k : Nat) (c : Ctx) (st : St) :
    table ms (k+1) "neg_include_excl" [.int b, .int x] c st = (.ok (.bool (decide (x < b))), st) := by
  refine table_call_pure' (m := InfRangeStep.«neg_include_excl») hf rfl
    ⟨{ st with env := [("ninf", .float (-Float.Model.inf)), ("b", .int b), ("x", .int x)] }, ?_, rfl, rfl⟩
  rw [InfRangeStep.Code.«neg_include_excl_eq»]
  simp only [InfRangeStep.Code.«neg_include_excl», RubyM.bind_run, var_run, List.zip, floatLitM_run,
    lit_run (fits_zero' c.mode), bindO_ok, assign_run, neg, negO_float, liftE, negOne_eval]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), div_zero_neginf]
  simp only [liftE, bindO_ok]
  have hE : Env.set (List.zipWith Prod.mk InfRangeStep.«neg_include_excl».params [Value.int b, Value.int x]) "ninf"
      (.float (-Float.Model.inf)) = [("ninf", .float (-Float.Model.inf)), ("b", .int b), ("x", .int x)] := by
    simp [Env.set, InfRangeStep.«neg_include_excl»]
  simp only [hE, show Env.lookup [("ninf", Value.float (-Float.Model.inf)), ("b", .int b), ("x", .int x)] "ninf" =
      .float (-Float.Model.inf) from rfl,
    show Env.lookup [("ninf", Value.float (-Float.Model.inf)), ("b", .int b), ("x", .int x)] "b" = .int b from rfl,
    show Env.lookup [("ninf", Value.float (-Float.Model.inf)), ("b", .int b), ("x", .int x)] "x" = .int x from rfl,
    rangeM_fi true (-Float.Model.inf) b (by simp [cmpIntFloat, floatModel_unpack_neginf]), bindO_ok]
  rw [dispatch_frange (f := "include?")]
  simp [frangeSend, frangeCover_neginf, liftE, Except.map]

/-- **`neg_each_count` の呼び出しの仕様**: `(a..ninf).each { ... }` はブロックを一度も呼ばないので、`neg_each_count(a)` は 0 を返す。 -/
theorem neg_each_count_call (ms : Methods) (hf : ms.find? "neg_each_count" = some InfRangeStep.«neg_each_count») (a : Int)
    (k : Nat) (c : Ctx) (st : St) (hfuel : 0 < c.fuel) :
    table ms (k + 1) "neg_each_count" [.int a] c st = (.ok (.int 0), st) := by
  let E : Env := [("c", .int 0), ("ninf", .float (-Float.Model.inf)), ("a", .int a)]
  refine table_call_pure' (m := InfRangeStep.«neg_each_count») hf rfl ⟨{ st with env := E }, ?_, rfl, rfl⟩
  rw [InfRangeStep.Code.«neg_each_count_eq»]
  simp only [InfRangeStep.Code.«neg_each_count», RubyM.bind_run, var_run, List.zip, floatLitM_run,
    lit_run (fits_zero' c.mode), bindO_ok, assign_run, neg, negO_float, liftE, negOne_eval]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), div_zero_neginf]
  simp only [liftE, bindO_ok]
  have hE : Env.set (Env.set (List.zipWith Prod.mk InfRangeStep.«neg_each_count».params [Value.int a]) "ninf"
      (.float (-Float.Model.inf))) "c" (.int 0) = E := by
    simp [E, Env.set, InfRangeStep.«neg_each_count»]
  simp only [hE, show Env.lookup E "a" = .int a from rfl, show Env.lookup E "ninf" = .float (-Float.Model.inf) from rfl,
    rangeM_if false a (-Float.Model.inf) (by simp [cmpIntFloat, floatModel_unpack_neginf]), bindO_ok]
  rw [sendBlock_frange (lo := .int a) (hi := .float (-Float.Model.inf)) (f := "each") (hb := rfl)]
  rw [each_negInf_empty floatModel_unpack_neginf hfuel]
  rfl

/-! ### 幅が Integer の前提を `0 < d`・`d < 0` で書いた形 -/

/-- **`first_over` の呼び出しの仕様（幅の前提を Integer の範囲で書いた形）**: `first_over_call` の前提 `PosStep (intToFloat d)` を、
`0 < d` と `d < 2^1024 - 2^970` に置き換えた形（`posStep_intToFloat`）。 -/
theorem first_over_call_int (ms : Methods) (hf : ms.find? "first_over" = some InfRangeStep.«first_over») (a d lim : Int)
    (K k : Nat) (c : Ctx) (st : St) (ha : a.natAbs < floatIntLimit) (hd : 0 < d) (hdl : d < floatIntLimit)
    (hpre : ∀ i < K, cmpIntFloat lim (fstepInfVal (intToFloat a) (intToFloat d) i) ≠ some .lt)
    (hK : cmpIntFloat lim (fstepInfVal (intToFloat a) (intToFloat d) K) = some .lt)
    (hKl : K < floatIntLimit) (hfuel : K < c.fuel) :
    table ms (k + 1) "first_over" [.int a, .int d, .int lim] c st =
      (.ok (.float (fstepInfVal (intToFloat a) (intToFloat d) K)), st) :=
  first_over_call ms hf a d lim K k c st ha (posStep_intToFloat hd hdl) hpre hK hKl hfuel

/-- **`first_over_excl` の呼び出しの仕様（幅の前提を Integer の範囲で書いた形）**: `first_over_excl_call` の前提 `PosStep (intToFloat d)` を、
`0 < d` と `d < 2^1024 - 2^970` に置き換えた形（`posStep_intToFloat`）。 -/
theorem first_over_excl_call_int (ms : Methods) (hf : ms.find? "first_over_excl" = some InfRangeStep.«first_over_excl») (a d lim : Int)
    (K k : Nat) (c : Ctx) (st : St) (ha : a.natAbs < floatIntLimit) (hd : 0 < d) (hdl : d < floatIntLimit)
    (hpre : ∀ i < K, cmpIntFloat lim (fstepInfVal (intToFloat a) (intToFloat d) i) ≠ some .lt)
    (hK : cmpIntFloat lim (fstepInfVal (intToFloat a) (intToFloat d) K) = some .lt)
    (hKl : K < floatIntLimit) (hfuel : K < c.fuel) :
    table ms (k + 1) "first_over_excl" [.int a, .int d, .int lim] c st =
      (.ok (.float (fstepInfVal (intToFloat a) (intToFloat d) K)), st) :=
  first_over_excl_call ms hf a d lim K k c st ha (posStep_intToFloat hd hdl) hpre hK hKl hfuel

/-- **`first_under` の呼び出しの仕様（幅の前提を Integer の範囲で書いた形）**: `first_under_call` の前提 `NegStep (intToFloat d)` を、
`d < 0` と `|d| < 2^1024 - 2^970` に置き換えた形（`negStep_intToFloat`）。 -/
theorem first_under_call_int (ms : Methods) (hf : ms.find? "first_under" = some InfRangeStep.«first_under») (a d lim : Int)
    (K k : Nat) (c : Ctx) (st : St) (ha : a.natAbs < floatIntLimit) (hd : d < 0) (hdl : d.natAbs < floatIntLimit)
    (hpre : ∀ i < K, cmpIntFloat lim (fstepInfVal (intToFloat a) (intToFloat d) i) ≠ some .gt)
    (hK : cmpIntFloat lim (fstepInfVal (intToFloat a) (intToFloat d) K) = some .gt)
    (hKl : K < floatIntLimit) (hfuel : K < c.fuel) :
    table ms (k + 1) "first_under" [.int a, .int d, .int lim] c st =
      (.ok (.float (fstepInfVal (intToFloat a) (intToFloat d) K)), st) :=
  first_under_call ms hf a d lim K k c st ha (negStep_intToFloat hd hdl) hpre hK hKl hfuel

end SpinelSem.Specs.InfRangeStep
