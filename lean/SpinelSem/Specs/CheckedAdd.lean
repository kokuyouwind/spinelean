import SpinelSem.SpecSupport
import SpinelSem.FromRuby.CheckedAdd
import SpinelSem.ErrinfoLemmas

/-!
# tests/programs/checked_add.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output_cruby`・`program_output_spinel`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`CheckedAdd.Code.<メソッド名>`）と、
それが評価器と一致すること（`CheckedAdd.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/CheckedAdd.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.CheckedAdd

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/checked_add.rb 全体の出力**（CRuby モード） -/
theorem program_output_cruby :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram .cruby fuel CheckedAdd.program =
      { stdout := "5\n9223372036854775807\n9223372036854775808\n-9223372036854775809\n", error := none } :=
  program_output_of_run (F := 100) (by run_output) (by simp)

/-- **tests/programs/checked_add.rb 全体の出力**（Spinel モード。CRuby モードと違う） -/
theorem program_output_spinel :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram .spinel fuel CheckedAdd.program =
      { stdout := "5\n9223372036854775807\nnil\nnil\n", error := none } :=
  program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby.CheckedAdd

/-- 2つの int64 の和。Spinel モードで範囲に収まらなければ `nil`。 -/
def sumOrNil (m : IntMode) (a b : Int) : Value := if m = .spinel ∧ inInt64 (a + b) = false then .nil else .int (a + b)

/-- 範囲に収まらない和は、Spinel モードでは RangeError。 -/
theorem add_overflow {a b : Int} (ha : inInt64 a = true) (hb : inInt64 b = true) (h : inInt64 (a + b) = false) :
    evalBinOp .spinel .add (.int a) (.int b) = .error (.exc "RangeError" "integer overflow in +") := by
  simp [evalBinOp, intBinOp, IntMode.checkArgs, IntMode.check, ha, hb, h]
  rfl

/-- **`checked_add(a, b)`** は、int64 の `a` と `b` の和を返す。Spinel モードで和が int64 に収まらないときだけ、RangeError を受け止めて nil を返す。
呼び出しの前後で状態は変わらない。 -/
theorem checked_add_call (k : Nat) (c : Ctx) (st : St) (a b : Int) (ha : inInt64 a = true) (hb : inInt64 b = true) :
    table [«checked_add»] (k + 1) "checked_add" [.int a, .int b] c st = (.ok (sumOrNil c.mode a b), st) := by
  have hbody : denote (table [«checked_add»] k) «checked_add».body c { st with env := [("a", .int a), ("b", .int b)] } =
      (.ok (sumOrNil c.mode a b), { st with env := [("a", .int a), ("b", .int b)] }) := by
    rw [Code.checked_add_eq]
    unfold Code.«checked_add» sumOrNil
    by_cases h : c.mode = .spinel ∧ inInt64 (a + b) = false
    · have hd := add_overflow ha hb h.2
      have hs : rescueSelect st.heap "RangeError" [{ classes := ["RangeError"], var := none }] = some (0, none) := by
        have := classAncestorsH_reserved st.heap "RangeError" "RangeError" (by decide) (by decide)
        simp only [rescueSelect, RescueArm.catches, List.isEmpty_cons, List.any_cons, this, Bool.true_or, ite_true, Bool.false_eq_true, ite_false]
      simp [rubym, rescueM, rescueO, pickM, binop, binopO, liftE, h.1, h.2, hd, hs]
    · have hf : Fits c.mode (a + b) := by
        cases hm : c.mode with
        | cruby => exact .inl rfl
        | spinel =>
          have := h
          simp only [hm, true_and, Bool.not_eq_false, inInt64, Bool.and_eq_true, decide_eq_true_eq] at this
          exact .inr this
      rw [ite_eq_right h]
      simp [rubym, rescueM, rescueO, binop, binopO, liftE, evalBinOp_add hf]
  rw [table_call (m := «checked_add») rfl rfl hbody]

/-- 結果が nil でなければ、それは正確な和。 -/
theorem checked_add_exact (m : IntMode) (a b : Int) (h : sumOrNil m a b ≠ .nil) : sumOrNil m a b = .int (a + b) := by
  unfold sumOrNil at *
  split at h
  · exact absurd rfl h
  · rename_i hn; rw [ite_eq_right hn]

end SpinelSem.Specs.CheckedAdd
