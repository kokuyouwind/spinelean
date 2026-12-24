import SpinelSem.KernelRfl
import SpinelSem.SpecSupport
import SpinelSem.FromRuby.UnitMethods

/-!
# tests/programs/unit_methods.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`UnitMethods.Code.<メソッド名>`）と、
それが評価器と一致すること（`UnitMethods.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/UnitMethods.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.UnitMethods

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/unit_methods.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel UnitMethods.program =
      { stdout := "60\n-72\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `define_method` を並べて作ったメソッド

`[[:feet, 12], [:yards, 36]].each { |name, inches| define_method("#{name}_to_inches") { |n| n * inches } }` は、読む前の書き換え
（`harness/source_rewrite_define_method.rb`、docs/decisions/2026-12-24-define-method.md）で、名前と `inches` を決めた2つの `def` になる。

- `feet_to_inches`・`yards_to_inches`: それぞれ `n * 12`・`n * 36` を返す
- `yards_eq_three_feet`: `n` ヤードは `3 * n` フィートと同じ長さになる

前提: Spinel モードでは、積が int64 に収まる。
-/

/-- `class Units` の後のメソッド表。 -/
abbrev methods : Methods := UnitMethods.«Units».methodsIn []

/-- **`Units.new.feet_to_inches(n)` は `n * 12`**（状態は変えない）。 -/
theorem feet_to_inches (n : Int) (k : Nat) (c : Ctx) (st : St) (h : Fits c.mode (n * 12)) :
    table methods (k + 1) (methodKey "Units" "feet_to_inches") [.obj "Units" [], .int n] c st = (.ok (.int (n * 12)), st) := by
  refine table_call_pure { st with env := [(selfKey, .obj "Units" []), ("n", .int n)] }
    (m := ClassMember.toMethod "Units" (.defn UnitMethods.Units.«feet_to_inches»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods k) UnitMethods.Units.«feet_to_inches».body c { st with env := [(selfKey, .obj "Units" []), ("n", .int n)] } = _
  rw [UnitMethods.Code.Units.«feet_to_inches_eq»]
  simp [UnitMethods.Code.Units.«feet_to_inches», rubym, Env.lookup, List.lookup, selfKey, evalBinOp_mul h]

/-- **`Units.new.yards_to_inches(n)` は `n * 36`**（状態は変えない）。 -/
theorem yards_to_inches (n : Int) (k : Nat) (c : Ctx) (st : St) (h : Fits c.mode (n * 36)) :
    table methods (k + 1) (methodKey "Units" "yards_to_inches") [.obj "Units" [], .int n] c st = (.ok (.int (n * 36)), st) := by
  refine table_call_pure { st with env := [(selfKey, .obj "Units" []), ("n", .int n)] }
    (m := ClassMember.toMethod "Units" (.defn UnitMethods.Units.«yards_to_inches»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods k) UnitMethods.Units.«yards_to_inches».body c { st with env := [(selfKey, .obj "Units" []), ("n", .int n)] } = _
  rw [UnitMethods.Code.Units.«yards_to_inches_eq»]
  simp [UnitMethods.Code.Units.«yards_to_inches», rubym, Env.lookup, List.lookup, selfKey, evalBinOp_mul h]

/-- **`n` ヤードと `3 * n` フィートは、同じ長さになる**。 -/
theorem yards_eq_three_feet (n : Int) (k : Nat) (c : Ctx) (st : St) (h : Fits c.mode (n * 36)) :
    table methods (k + 1) (methodKey "Units" "yards_to_inches") [.obj "Units" [], .int n] c st =
      table methods (k + 1) (methodKey "Units" "feet_to_inches") [.obj "Units" [], .int (3 * n)] c st := by
  have e : 3 * n * 12 = n * 36 := by omega
  rw [yards_to_inches n k c st h, feet_to_inches (3 * n) k c st (by rw [e]; exact h), e]

end SpinelSem.Specs.UnitMethods
