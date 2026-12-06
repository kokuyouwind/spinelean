import SpinelSem.SpecSupport
import SpinelSem.FromRuby.FloatRangeSpec
import SpinelSem.FloatRangeLemmas

/-!
# tests/programs/float_range_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FloatRangeSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`FloatRangeSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FloatRangeSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FloatRangeSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/float_range_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FloatRangeSpec.program =
      { stdout := "true\ntrue\ntrue\nfalse\n\"C\"\n\"B\"\n\"B\"\n\"A\"\n\"?\"\n2.5\n5.8\n7.0\n[0.0, 0.25, 0.5, 0.75, 1.0]\n\"can't iterate from Float\"\n\"can't iterate from Float\"\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階97: Float の Range

docs/decisions/2026-12-05-float-range.md。補題は `lean/SpinelSem/FloatRangeLemmas.lean`。比べ方はどれも IEEE（`cmpFloat`。NaN とは
どの比較も偽）。

- `in_unit_call`: `in_unit?(v)`（Float）は `0.0 <= v && v <= 1.0`
- `grade_call`: `grade(v)`（Float）は、`0.0...60.0` なら "C"、`60.0...80.0` なら "B"、`80.0..100.0` なら "A"、どれでもなければ "?"
  （`gradeIdx` が `when` の番号）
- `step_sum_call`: `step_sum(a, b, u)`（Float。`a..b` が作れて `u` が 0 でない）は、`(a..b).step(u)` が渡す値の列 `ys`
  （`ruby_float_step` の値）を `0.0` から順に足した和。`ys` のどの値も `b` を越えないことは `frange_step_le_end`
- `iter_error_call`: `iter_error(a, b)`（Float）は、`(a..b).uniq` が TypeError になるので、そのメッセージ "can't iterate from Float"
-/

/-- 区切りに使うリテラルどうしは比べられる（NaN でない）。 -/
theorem lit01 : (cmpFloat (floatLit 0 (-1)) (floatLit 10 (-1))).isSome = true := by
  decide +kernel

/-- **`in_unit?(v)` の仕様**（Float の値）: `(0.0..1.0).include?(v)` は IEEE の比較で `0.0 <= v && v <= 1.0`（状態は変えない）。 -/
theorem in_unit_call (ms : Methods) (hf : ms.find? "in_unit?" = some FloatRangeSpec.«in_unit?») (v : Float.Model) (k : Nat)
    (c : Ctx) (st : St) :
    table ms (k + 1) "in_unit?" [.float v] c st =
      (.ok (.bool (ordLe (cmpFloat (floatLit 0 (-1)) v) && ordLe (cmpFloat v (floatLit 10 (-1))))), st) := by
  refine table_call_pure { st with env := [("x", .float v)] } hf rfl ?_ rfl rfl
  show denote (table ms k) FloatRangeSpec.«in_unit?».body c { st with env := [("x", .float v)] } = _
  rw [FloatRangeSpec.Code.«in_unit?_eq»]
  simp only [FloatRangeSpec.Code.«in_unit?», RubyM.bind_run, floatLitM_run, bindO_ok,
    rangeM_ff false _ _ lit01, var_run]
  rw [dispatch_frange (f := "include?")]
  rfl


/-- 区分けの番号（`when` の何番目か。どれにも入らなければ 3）。比べ方は IEEE（NaN はどれにも入らない）。 -/
def gradeIdx (v : Float.Model) : Nat :=
  if ordLe (cmpFloat (floatLit 0 (-1)) v) && ordLt (cmpFloat v (floatLit 600 (-1))) then 0
  else if ordLe (cmpFloat (floatLit 600 (-1)) v) && ordLt (cmpFloat v (floatLit 800 (-1))) then 1
  else if ordLe (cmpFloat (floatLit 800 (-1)) v) && ordLe (cmpFloat v (floatLit 1000 (-1))) then 2
  else 3

theorem lit_0_60 : (cmpFloat (floatLit 0 (-1)) (floatLit 600 (-1))).isSome = true := by decide +kernel
theorem lit_60_80 : (cmpFloat (floatLit 600 (-1)) (floatLit 800 (-1))).isSome = true := by decide +kernel
theorem lit_80_100 : (cmpFloat (floatLit 800 (-1)) (floatLit 1000 (-1))).isSome = true := by decide +kernel

theorem grade_select (mode : IntMode) (v : Float.Model) :
    caseSelect mode (.float v)
      [[(.frange (.float false 0 (-1)) (.float false 600 (-1)) true)], [(.frange (.float false 600 (-1)) (.float false 800 (-1)) true)],
        [(.frange (.float false 800 (-1)) (.float false 1000 (-1)) false)]] = .ok (gradeIdx v) := by
  simp only [caseSelect, patsMatch, casePat_frange_float, mkFRange_ff _ _ _ lit_0_60, mkFRange_ff _ _ _ lit_60_80,
    mkFRange_ff _ _ _ lit_80_100, caseEq_frange]
  simp only [frangeCover, frangeCover.frangeCoverN, RangeEnd.isNil, Bool.false_or, Value.isObj_float, Bool.false_eq_true, ite_false, numOrd, RangeEnd.toValue, Except.map, gradeIdx]
  by_cases h0 : (ordLe (cmpFloat (floatLit 0 (-1)) v) && ordLt (cmpFloat v (floatLit 600 (-1)))) = true
  · simp [h0, Value.truthy]
  by_cases h1 : (ordLe (cmpFloat (floatLit 600 (-1)) v) && ordLt (cmpFloat v (floatLit 800 (-1)))) = true
  · simp [h0, h1, Value.truthy]
  by_cases h2 : (ordLe (cmpFloat (floatLit 800 (-1)) v) && ordLe (cmpFloat v (floatLit 1000 (-1)))) = true
  · simp [h0, h1, h2, Value.truthy]
  · simp [h0, h1, h2, Value.truthy]


/-- `grade` が返す文字列。 -/
def gradeName (v : Float.Model) : String :=
  match gradeIdx v with
  | 0 => "C"
  | 1 => "B"
  | 2 => "A"
  | _ => "?"

/-- **`grade(v)` の仕様**（Float の値）: `gradeName v`（状態は変えない）。 -/
theorem grade_call (ms : Methods) (hf : ms.find? "grade" = some FloatRangeSpec.«grade») (v : Float.Model) (k : Nat)
    (c : Ctx) (st : St) :
    table ms (k + 1) "grade" [.float v] c st = (.ok (.str (gradeName v)), st) := by
  refine table_call_pure { st with env := [("score", .float v)] } hf rfl ?_ rfl rfl
  show denote (table ms k) FloatRangeSpec.«grade».body c { st with env := [("score", .float v)] } = _
  rw [FloatRangeSpec.Code.«grade_eq»]
  simp only [FloatRangeSpec.Code.«grade», RubyM.bind_run, var_run, bindO_ok, caseM_run]
  erw [grade_select]
  rw [caseO_ok]
  unfold gradeName
  have hi : gradeIdx v = 0 ∨ gradeIdx v = 1 ∨ gradeIdx v = 2 ∨ gradeIdx v = 3 := by
    unfold gradeIdx; split <;> (try split) <;> (try split) <;> simp
  rcases hi with h | h | h | h <;> rw [h] <;> rfl


/-- `ys` のはじめの `i` 個を `0.0` から順に足した和（倍精度の足し算）。 -/
def stepPsum (ys : List Float.Model) (i : Nat) : Float.Model := (ys.take i).foldl (· + ·) (floatLit 0 (-1))

/-- **`step_sum(a, b, u)` の仕様**（Float の値）: `a..b` が作れて（NaN でない）幅 `u` が 0 でなければ、`(a..b).step(u)` が渡す値の列
`ys`（`i` 番目が `floatStepAt` の `i` 回目）を `0.0` から順に足した和を返す（状態は変えない。値の数が fuel より少ないこと）。 -/
theorem step_sum_call (ms : Methods) (hf : ms.find? "step_sum" = some FloatRangeSpec.«step_sum») (a b u : Float.Model)
    (k : Nat) (c : Ctx) (st : St) (hn : (cmpFloat a b).isSome = true) (hz : isZero u = false) (ys : List Float.Model)
    (hys : ∀ i, floatStepAt a b u (floatStepSize a b u false) i = ys[i]?) (hfuel : ys.length < c.fuel) :
    table ms (k + 1) "step_sum" [.float a, .float b, .float u] c st = (.ok (.float (stepPsum ys ys.length)), st) := by
  let S : Nat → St := fun i =>
    { env := [("t", .float (stepPsum ys i)), ("a", .float a), ("b", .float b), ("s", .float u)], out := st.out,
      heap := st.heap, frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s' =>
    (blockM ["x"] ["x"] (do assign "t" (← binop .add (← var "t") (← var "x")))).run ws c s'
  have hE : blockSendO c.mode blk c.fuel (.frange (.float a) (.float b) false) "step" [.float u] (S 0) =
      (.ok (.frange (.float a) (.float b) false), S ys.length) := by
    have hstep : ∀ i (hi : i < ys.length) s', s' = S i → ∃ v s'',
        blk [.float ys[i]] s' = (.ok v, s'') ∧ s'' = S (i + 1) := by
      intro i hi s' hs'
      subst hs'
      have hsum : stepPsum ys (i + 1) = stepPsum ys i + ys[i] := by
        simp only [stepPsum]
        rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hi]
        rfl
      refine ⟨.float (stepPsum ys (i + 1)), S (i + 1), ?_, rfl⟩
      simp [List.lookup, blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        binop_float, evalBinOp, floatBinOp, Value.toFloat?, hsum, liftE]
    obtain ⟨s', h, hs'⟩ := frange_step_inv (mode := c.mode) (blk := blk) (bound := c.fuel) (st := S 0) (lo := .float a)
      (hi := .float b) (x := false) (s := .float u) rfl hz ys hys (fun i s' => s' = S i) hstep hfuel rfl
    rw [h, hs']
  refine table_call_pure (m := FloatRangeSpec.«step_sum») (S ys.length) hf rfl ?_ rfl
  rw [FloatRangeSpec.Code.«step_sum_eq»]
  have hs0 : St.mk (Env.set [("a", Value.float a), ("b", Value.float b), ("s", Value.float u)] "t" (Value.float (floatLit 0 (-1))))
      st.out st.heap st.frames = S 0 := by
    simp [S, Env.set, stepPsum]
  have hp : FloatRangeSpec.«step_sum».params = ["a", "b", "s"] := rfl
  simp only [FloatRangeSpec.Code.«step_sum», hp, RubyM.bind_run, bindO_ok, floatLitM_run, assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "a" (.float a) (by simp [S, Env.lookup_cons]), bindO_ok, hv "b" (.float b) (by simp [S, Env.lookup_cons]), bindO_ok,
    rangeM_ff false a b hn, bindO_ok, hv "s" (.float u) (by simp [S, Env.lookup_cons]), bindO_ok, sendBlock_frange (lo := .float a) (f := "step") (hb := rfl), hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons]


/-- `rescue TypeError => e` は TypeError を捕まえる（ヒープによらない）。 -/
theorem rescueSelect_typeError (h : Heap) :
    rescueSelect h "TypeError" [{ classes := ["TypeError"], var := some (MTarget.var "e") }] = some (0, some (.var "e")) := by
  simp only [rescueSelect, RescueArm.catches, classAncestorsH]
  generalize h.length = n
  have hx : isExcClass "TypeError" = true := by decide
  have hm : "TypeError" ∈ classAncestors "TypeError" := by decide
  cases n <;> simp [ancestorsH, hx, hm]

/-- **`iter_error(a, b)` の仕様**（Float の値）: `(a..b).uniq` が TypeError で止まり、`rescue` がそのメッセージを返す
（ヒープには `uniq` の作業用のオブジェクトが残りうるが、出力は変えない）。 -/
theorem iter_error_call (ms : Methods) (hf : ms.find? "iter_error" = some FloatRangeSpec.«iter_error»)
    (hms : NoDef ms "Range#uniq") (a b : Float.Model) (hn : (cmpFloat a b).isSome = true) (k : Nat) (c : Ctx) (st : St) :
    ∃ st', table ms (k + 2) "iter_error" [.float a, .float b] c st = (.ok (.str "can't iterate from Float"), st') ∧
      st'.out = st.out := by
  obtain ⟨s1, hu, ho⟩ := frange_uniq_call (ms := ms) (k := k) (a := a) (hi := .float b) (x := false) (c := c)
    (st := { st with env := [("a", .float a), ("b", .float b)] }) hms
  have hd : dispatch (table ms (k + 1)) (.frange (.float a) (.float b) false) "uniq" [] c
      { st with env := [("a", .float a), ("b", .float b)] } =
      (.error (.exc "TypeError" "can't iterate from Float"), s1) := by
    rw [← hu]; rfl
  have hbody : (do
      let _ ← dispatch (table ms (k + 1)) (← rangeM false (← var "a") (← var "b")) "uniq" []
      strLit "none" : RubyM Value) c { st with env := [("a", .float a), ("b", .float b)] } =
      (.error (.exc "TypeError" "can't iterate from Float"), s1) := by
    simp only [RubyM.bind_run, var_run, bindO_ok]
    erw [rangeM_ff false a b hn]
    rw [bindO_ok, hd]
    rfl
  refine ⟨_, table_call (st2 := { s1 with env := s1.env.set "e" (.exc "TypeError" "can't iterate from Float" .nil) })
    hf rfl ?_, ?_⟩
  · rw [FloatRangeSpec.Code.«iter_error_eq»]
    have hp : FloatRangeSpec.«iter_error».params = ["a", "b"] := rfl
    simp only [FloatRangeSpec.Code.«iter_error», hp, List.zip_cons_cons, List.zip_nil_left]
    rw [rescueM_caught_var hbody (rescueSelect_typeError _) (by simp)]
    rfl
  · simpa using ho


end SpinelSem.Specs.FloatRangeSpec
