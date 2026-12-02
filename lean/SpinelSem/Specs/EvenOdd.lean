import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EvenOdd

/-!
# tests/programs/even_odd.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EvenOdd.Code.<メソッド名>`）と、
それが評価器と一致すること（`EvenOdd.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EvenOdd.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EvenOdd

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/even_odd.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EvenOdd.program =
      { stdout := "true\nfalse\ntrue\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-! ## gcd.rb -/

/-! ## even_odd.rb（相互再帰） -/

/-- `even?(n)` は n が偶数かを、`odd?(n)` は n が奇数かを返し、状態を変えない（n はモードの範囲に収まる非負の整数）。 -/
theorem evenOdd_call (m : IntMode) (n : Nat) (hn : m = .cruby ∨ (n : Int) ≤ int64Max) (k : Nat)
    (hk : n + 1 ≤ k) (c : Ctx) (hc : c.mode = m) (st : St) :
    table [EvenOdd.«odd?», EvenOdd.«even?»] k "even?" [.int n] c st = (.ok (.bool (decide (n % 2 = 0))), st) ∧
    table [EvenOdd.«odd?», EvenOdd.«even?»] k "odd?" [.int n] c st = (.ok (.bool (decide (n % 2 = 1))), st) := by
  have hmax : int64Max = 9223372036854775807 := rfl
  induction n generalizing k st with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hfs : ∀ z : Int, 0 ≤ z → z ≤ 9223372036854775807 → Fits c.mode z := fun z h0 h1 => fits_of_nonneg h0 h1
    have hpe : EvenOdd.«even?».params = ["n"] := rfl
    have hpo : EvenOdd.«odd?».params = ["n"] := rfl
  · constructor
    · refine table_call_pure { st with env := [("n", .int ((0 : Nat) : Int))] } (m := EvenOdd.«even?») rfl rfl ?_ rfl
      rw [EvenOdd.Code.«even?_eq»]
      simp [rubym, EvenOdd.Code.«even?», hpe]
    · refine table_call_pure { st with env := [("n", .int ((0 : Nat) : Int))] } (m := EvenOdd.«odd?») rfl rfl ?_ rfl
      rw [EvenOdd.Code.«odd?_eq»]
      simp [rubym, EvenOdd.Code.«odd?», hpo]
  · have hsub : Fits c.mode (((n + 1 : Nat) : Int) - 1) := by
      rw [hc]; exact fits_of_or (by rcases hn with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
    have e1 : ((n + 1 : Nat) : Int) - 1 = ((n : Nat) : Int) := by omega
    have ih' := ih (by rcases hn with h | h; exact .inl h; exact .inr (by omega)) k (by omega)
    have ihe := fun st => (ih' st).1
    have iho := fun st => (ih' st).2
    have hne : ¬ (((n + 1 : Nat) : Int) = 0) := by omega
    constructor
    · refine table_call_pure { st with env := [("n", .int ((n + 1 : Nat) : Int))] } (m := EvenOdd.«even?»)
        rfl rfl ?_ rfl
      rw [EvenOdd.Code.«even?_eq»]
      simp only [EvenOdd.Code.«even?», hpe, RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith,
        List.lookup, beq_self_eq_true, bindO_ok, lit_run (hfs 0 (by omega) (by omega)),
        lit_run (hfs 1 (by omega) (by omega)), binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_eq, evalBinOp_sub hsub, liftE_ok, truthy_bool,
        hne, decide_false, Bool.false_eq_true, ite_false, e1, iho]
      congr 3; apply decide_eq_decide.mpr; omega
    · refine table_call_pure { st with env := [("n", .int ((n + 1 : Nat) : Int))] } (m := EvenOdd.«odd?»)
        rfl rfl ?_ rfl
      rw [EvenOdd.Code.«odd?_eq»]
      simp only [EvenOdd.Code.«odd?», hpo, RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith,
        List.lookup, beq_self_eq_true, bindO_ok, lit_run (hfs 0 (by omega) (by omega)),
        lit_run (hfs 1 (by omega) (by omega)), binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_eq, evalBinOp_sub hsub, liftE_ok, truthy_bool,
        hne, decide_false, Bool.false_eq_true, ite_false, e1, ihe]
      congr 3; apply decide_eq_decide.mpr; omega

/-- **even_odd.rb の `even?` は、どちらのモードでも、int64 に収まる非負の n に対して「n が偶数か」を出力する。** -/
theorem even_rb (m : IntMode) (n : Nat) (hn : (n : Int) ≤ int64Max) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel [.defn EvenOdd.«even?», .defn EvenOdd.«odd?», .expr (.puts [.call "even?" [.int n]])] =
        { stdout := if n % 2 = 0 then "true\n" else "false\n", error := none } := by
  have hmax : int64Max = 9223372036854775807 := rfl
  have h := callsProgram_correct m [EvenOdd.«even?», EvenOdd.«odd?»] [("even?", [(n : Int)])]
    [.bool (decide (n % 2 = 0))]
    (fun fx hfx x hx => by
      simp at hfx; subst hfx; simp at hx; subst hx; exact fits_of_nonneg (by omega) (by omega))
    ⟨n + 1, fun k hk => .cons (fun st => (evenOdd_call m n (.inr hn) k hk _ rfl st).1) .nil⟩
  refine h.imp fun N hN fuel hf => (hN fuel hf).trans ?_
  by_cases h2 : n % 2 = 0 <;> simp [expectedLines, Value.toS, h2]

/-- **even_odd.rb をそのまま実行すると、どちらのモードでも `true`、`false`、`true` を出力して正常終了する。** -/
theorem evenOdd_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel EvenOdd.program = { stdout := "true\nfalse\ntrue\n", error := none } := by
  have hmax : int64Max = 9223372036854775807 := rfl
  have h := callsProgram_correct m [EvenOdd.«even?», EvenOdd.«odd?»]
    [("even?", [10]), ("odd?", [10]), ("odd?", [7])]
    [.bool (decide (10 % 2 = 0)), .bool (decide (10 % 2 = 1)), .bool (decide (7 % 2 = 1))]
    (fun fx hfx x hx => by
      simp at hfx
      rcases hfx with rfl | rfl | rfl <;> simp at hx <;> subst hx <;> exact fits_of_nonneg (by omega) (by omega))
    ⟨11, fun k hk => .cons (fun st => (evenOdd_call m 10 (.inr (by omega)) k hk _ rfl st).1)
      (.cons (fun st => (evenOdd_call m 10 (.inr (by omega)) k hk _ rfl st).2)
        (.cons (fun st => (evenOdd_call m 7 (.inr (by omega)) k (by omega) _ rfl st).2) .nil))⟩
  exact h

end SpinelSem.Specs.EvenOdd
