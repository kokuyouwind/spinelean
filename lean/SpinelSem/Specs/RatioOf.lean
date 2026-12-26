import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RatioOf
import SpinelSem.BoundaryLemmas
import SpinelSem.Specs.IntArrays

/-!
# tests/programs/ratio_of.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RatioOf.Code.<メソッド名>`）と、
それが評価器と一致すること（`RatioOf.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RatioOf.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RatioOf

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ratio_of.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RatioOf.program =
      { stdout := "(3/2)\n(-1/3)\n(3/2)\ndivided by 0\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- `n / w` を既約にしたときに、分子と分母を割る数（分母が正になる向き）。 -/
def reducer (n w : Int) : Int := if w < 0 then -(Int.gcd n w) else Int.gcd n w

/-- `n / w` を既約にした Rational。 -/
def ratio (n w : Int) : Value := ratObj (n / reducer n w) (w / reducer n w)

/-- モードの範囲に収まる Rational か（CRuby モードはいつも、Spinel モードは分子・分母が int64 のとき）。 -/
def RatFits (m : IntMode) (n w : Int) : Prop :=
  m = .spinel → (n / reducer n w).natAbs < 2 ^ 63 ∧ (w / reducer n w).natAbs < 2 ^ 63

/-- **既約分数**: `ratio n w` の分子と分母を掛け戻すと `n`・`w` になり、分母は正で、分子と分母は互いに素。 -/
theorem ratio_spec (n w : Int) (hw : w ≠ 0) :
    n / reducer n w * reducer n w = n ∧ w / reducer n w * reducer n w = w ∧ 0 < w / reducer n w ∧
      Int.gcd (n / reducer n w) (w / reducer n w) = 1 := by
  have hg : 0 < (Int.gcd n w : Int) := by exact_mod_cast Int.gcd_pos_of_ne_zero_right n hw
  have h1 : (Int.gcd n w : Int) ∣ n := Int.gcd_dvd_left ..
  have h2 : (Int.gcd n w : Int) ∣ w := Int.gcd_dvd_right ..
  have hc : Int.gcd (n / (Int.gcd n w : Int)) (w / (Int.gcd n w : Int)) = 1 := by
    rw [Int.gcd_ediv h1 h2]; simp; exact Nat.div_self (by exact_mod_cast hg)
  unfold reducer
  split
  · refine ⟨Int.ediv_mul_cancel (Int.neg_dvd.2 h1), Int.ediv_mul_cancel (Int.neg_dvd.2 h2), ?_, ?_⟩
    · rw [Int.ediv_neg]
      have := Int.ediv_mul_cancel h2
      have : w / (Int.gcd n w : Int) < 0 := by
        rcases Int.lt_or_le (w / (Int.gcd n w : Int)) 0 with h | h
        · exact h
        · have := Int.mul_nonneg h (Int.le_of_lt hg); omega
      omega
    · rw [Int.ediv_neg, Int.ediv_neg, Int.gcd_neg, Int.neg_gcd]; exact hc
  · refine ⟨Int.ediv_mul_cancel h1, Int.ediv_mul_cancel h2, ?_, hc⟩
    have := Int.ediv_mul_cancel h2
    rcases Int.lt_or_le 0 (w / (Int.gcd n w : Int)) with h | h
    · exact h
    · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.le_of_lt hg)
      rw [Int.neg_mul] at this; omega

/-- 組み込みの計算 `n.%rat("/", 1, w, 1)`。 -/
theorem ratOpE_div (m : IntMode) (n w : Int) (hw : w ≠ 0) (hf : RatFits m n w) :
    ratOpE m "/" n 1 w 1 = .ok (ratio n w) := by
  simp only [ratOpE, Int.mul_one, Int.one_mul, hw, ite_false, ratResultE]
  cases m
  · rfl
  · obtain ⟨h1, h2⟩ := hf rfl
    have ok : ∀ x : Int, x.natAbs < 2 ^ 63 → inInt64 x = true := fun x hx => (inInt64_iff x).2 (by omega)
    have h := And.intro (ok _ h1) (ok _ h2)
    simp only [ratio, reducer] at *
    simp [h.1, h.2]

/-- 分子・分母が int64 で、約分した結果が収まらなければ、Spinel モードでは RangeError（`-2^63 / -1` など）。 -/
theorem ratOpE_div_overflow (n w : Int) (hw : w ≠ 0) (hn : inInt64 n = true) (hd : inInt64 w = true)
    (h : inInt64 (n / reducer n w) = false ∨ inInt64 (w / reducer n w) = false) :
    ratOpE .spinel "/" n 1 w 1 = .error ratRangeErr := by
  simp only [ratOpE, Int.mul_one, Int.one_mul, hw, ite_false, ratResultE, reducer] at *
  rcases h with h | h <;> simp [hn, hd, h, inInt64_iff]

theorem builtinEnumTarget_ratInit :
    builtinEnumTarget? (ctorName "Rational") =
      some ({ name := ctorName "Rational", params := [ctorKey, cmpA, cmpB], defaults := [.int 1], body := ratCtorE }, false) := by
  kernel_rfl

/-- プログラムが Rational のメソッドを定義していない。 -/
structure NoRat (ms : Methods) : Prop where
  init : NoDef ms (ctorName "Rational")
  num : NoDef ms (methodKey "Rational" "numerator")
  den : NoDef ms (methodKey "Rational" "denominator")

theorem rat_numerator {ms : Methods} (h : NoRat ms) (a b : Int) (k : Nat) (c : Ctx) (st : St) :
    dispatch (table ms (k + 1)) (ratObj a b) "numerator" [] c st = (.ok (.int a), st) := by
  have hd : dispatch (table ms (k + 1)) (ratObj a b) "numerator" [] c st =
      table ms (k + 1) (methodKey "Rational" "numerator") [ratObj a b] c st := by
    simp [ratObj, dispatch, dispatchO, allocName]
  rw [hd]
  refine Specs.IntArrays.table_builtin_call_pure (m := ratM "numerator" [] [] ratN) { st with env := [(selfKey, ratObj a b)] } h.num
    (by kernel_rfl) (by decide) rfl ?_ rfl
  simp [ratM, enumMethod, ratN, ratObj, denote, rubym, ivar, ivarO, curRef, evalIvar, curFields, liftE, List.lookup, Env.lookup, selfKey, ctorKey]

theorem rat_denominator {ms : Methods} (h : NoRat ms) (a b : Int) (k : Nat) (c : Ctx) (st : St) :
    dispatch (table ms (k + 1)) (ratObj a b) "denominator" [] c st = (.ok (.int b), st) := by
  have hd : dispatch (table ms (k + 1)) (ratObj a b) "denominator" [] c st =
      table ms (k + 1) (methodKey "Rational" "denominator") [ratObj a b] c st := by
    simp [ratObj, dispatch, dispatchO, allocName]
  rw [hd]
  refine Specs.IntArrays.table_builtin_call_pure (m := ratM "denominator" [] [] ratD) { st with env := [(selfKey, ratObj a b)] } h.den
    (by kernel_rfl) (by decide) rfl ?_ rfl
  simp [ratM, enumMethod, ratD, ratObj, denote, rubym, ivar, ivarO, curRef, evalIvar, curFields, liftE, List.lookup, Env.lookup, selfKey, ctorKey]

/-- **`Rational(n, w)`**（Integer どうし）は、既約分数の Rational を返し、状態を変えない。 -/
theorem rational_new {ms : Methods} (h : NoRat ms) (n w : Int) (hw : w ≠ 0) (k : Nat) (c : Ctx) (st : St)
    (hf : RatFits c.mode n w) : newObj (table ms (k + 2)) "Rational" [.int n, .int w] c st = (.ok (ratio n w), st) := by
  have hq := ratOpE_div c.mode n w hw hf
  have h1 := rat_numerator h (n / reducer n w) (w / reducer n w) k c
  have h2 := rat_denominator h (n / reducer n w) (w / reducer n w) k c
  have e1 : ∀ x : Int, evalSend c.mode (.int x) "numerator" [] = .ok (.int x) := fun _ => rfl
  have e2 : ∀ x : Int, evalSend c.mode (.int x) "denominator" [] = .ok (.int 1) := fun _ => rfl
  have e3 : evalSend c.mode (.int n) "%rat" [.str "/", .int 1, .int w, .int 1] = .ok (ratio n w) := hq
  have hI : ("Integer" ∈ reservedClassNames) = True := by simp; decide
  unfold newObj
  refine Specs.IntArrays.table_builtin_call_pure
    { st with env := [(ctorKey, ratio n w), ("%q", ratio n w), (cmpA, .int n), (cmpB, .int w)] } h.init builtinEnumTarget_ratInit (by decide) rfl ?_ rfl
  simp [ratCtorE, denote, rubym, ratLikeE, ratA, numE, denE, var, Env.lookup, List.lookup, isAM_run, isAVH, ctorKey, cmpA, cmpB, hI, denoteArgs, e1, e2, e3, ratio, h1, Env.set, liftE]
  rw [ivarSet_run_of (cls := "Rational") (fs := []) _ _ (by rfl)]
  have hq1 : ∀ v : Value, Env.set [("%q", ratObj (n / reducer n w) (w / reducer n w)), ("%ctor", v), ("%a", .int n), ("%b", .int w)]
      ctorKey = fun u => [("%ctor", u), ("%q", ratObj (n / reducer n w) (w / reducer n w)), ("%a", .int n), ("%b", .int w)] := fun _ => rfl
  simp only [hq1, bindO, List.lookup, String.reduceBEq, h2]
  rw [ivarSet_run_of (cls := "Rational") (fs := [("@n", .int (n / reducer n w))]) _ _ (by rfl)]
  rfl

open SpinelSem.FromRuby.RatioOf

/-- プログラムの5つの `def` を順に評価した後のメソッド表。 -/
def ms : Methods :=
  [«ratio_of», «__sr_fill_invalid», «__sr_fill_rational_text», «__sr_fill_rational_operand», «__sr_fill_rational2»]

theorem ms_noRat : NoRat ms where
  init := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
  num := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
  den := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- **`ratio_of(n, whole)` の仕様**: `whole` が 0 でなければ、`n / whole` を既約にした Rational（`ratio`。分子と分母の大きさは
CRuby モードでは自由、Spinel モードでは int64 まで）を返し、状態を変えない。`ratio` が既約で、値が `n / whole` であることは `ratio_spec`。 -/
theorem ratio_of_call (k : Nat) (c : Ctx) (st : St) (n w : Int) (hw : w ≠ 0) (hf : RatFits c.mode n w) :
    table ms (k + 4) "ratio_of" [.int n, .int w] c st = (.ok (ratio n w), st) := by
  have hI : ("Integer" ∈ reservedClassNames) = True := by simp; decide
  have hN : ("NilClass" ∈ reservedClassNames) = True := by simp; decide
  have hx : isAV (.int n) "NilClass" = false ∧ isAV (.int w) "NilClass" = false ∧ isAV (.int n) "Integer" = true ∧
      isAV (.int w) "Integer" = true := ⟨by rfl, by rfl, by rfl, by rfl⟩
  have h1 : ∀ (x : Int) (s : St), table ms (k + 2) "__sr_fill_rational_operand" [.int x, .bool true] c s = (.ok (.int x), s) := by
    intro x s
    have hx : isAV (.int x) "Integer" = true := by rfl
    refine table_call_pure (m := «__sr_fill_rational_operand») { s with env := [("x", .int x), ("must", .bool true)] } rfl rfl ?_ rfl
    rw [Code.«__sr_fill_rational_operand_eq»]
    show Code.«__sr_fill_rational_operand» _ _ { s with env := [("x", .int x), ("must", .bool true)] } = _
    simp [Code.«__sr_fill_rational_operand», rubym, isAM_run, isAVH, hI, hx, Env.lookup, List.lookup]
  have h2 : ∀ s : St, table ms (k + 3) "__sr_fill_rational2" [.int n, .int w, .bool true] c s = (.ok (ratio n w), s) := by
    intro s
    refine table_call_pure (m := «__sr_fill_rational2»)
      { s with env := [("y", .int w), ("x", .int n), ("a", .int n), ("b", .int w), ("must", .bool true)] } rfl rfl ?_ rfl
    rw [Code.«__sr_fill_rational2_eq»]
    show Code.«__sr_fill_rational2» _ _ { s with env := [("a", .int n), ("b", .int w), ("must", .bool true)] } = _
    simp [Code.«__sr_fill_rational2», rubym, isAM_run, isAVH, hI, hN, hx, h1, Env.lookup, Env.set, List.lookup, rational_new ms_noRat n w hw k c _ hf]
  refine table_call_pure (m := «ratio_of») { st with env := [("n", .int n), ("whole", .int w)] } rfl rfl ?_ rfl
  rw [Code.«ratio_of_eq»]
  show Code.«ratio_of» _ _ { st with env := [("n", .int n), ("whole", .int w)] } = _
  simp [Code.«ratio_of», rubym, Env.lookup, List.lookup, h2]

end SpinelSem.Specs.RatioOf
