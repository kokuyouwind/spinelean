import SpinelSem.KernelRfl
import SpinelSem.SpecSupport
import SpinelSem.FromRuby.TaxMethod

/-!
# tests/programs/tax_method.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`TaxMethod.Code.<メソッド名>`）と、
それが評価器と一致すること（`TaxMethod.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/TaxMethod.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.TaxMethod

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/tax_method.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel TaxMethod.program =
      { stdout := "220\n60\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### クラスの関数の Method を呼ぶメソッド

`Tax.method(:with_tax).call(n)` は、読む前の書き換え（`harness/source_rewrite_dispatch.rb`、docs/decisions/2026-12-25-method-values.md）で、
`Tax.with_tax(n)` の呼び出しになる。

- `total_spec`: `total(n)` は `n + n / 10`（割り算は切り下げ）を返す。`n` は負でもよい
- `tax_bounds`: 足した額の10倍は `n` 以下で、`n` との差は 10 より小さい

前提: Spinel モードでは、足した結果が int64 に収まる（`n / 10` は `n` が int64 なら収まる）。
-/

/-- `Tax.with_tax(n)` の値。 -/
def withTax (n : Int) : Int := n + n.fdiv 10

/-- `def total` の後のメソッド表。 -/
abbrev methods : Methods := TaxMethod.«total» :: TaxMethod.«Tax».methodsIn []

theorem with_tax_call (n : Int) (k : Nat) (c : Ctx) (st : St) (hd : Fits c.mode (n.fdiv 10)) (h : Fits c.mode (withTax n)) :
    table methods (k + 1) "Tax.with_tax" [.int n] c st = (.ok (.int (withTax n)), st) := by
  refine table_call_pure { st with env := [("n", .int n)] }
    (m := { name := "Tax.with_tax", params := ["n"], body := TaxMethod.Tax.«self.with_tax».body }) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods k) TaxMethod.Tax.«self.with_tax».body c { st with env := [("n", .int n)] } = _
  rw [TaxMethod.Code.Tax.«self.with_tax_eq»]
  simp [TaxMethod.Code.Tax.«self.with_tax», rubym, Env.lookup, List.lookup, withTax, evalBinOp_div (by decide) hd,
    evalBinOp_add (show Fits c.mode (n + n.fdiv 10) from h)]

/-- **`total(n)` は `n + n / 10`**（状態は変えない）。 -/
theorem total_spec (n : Int) (k : Nat) (c : Ctx) (st : St) (hd : Fits c.mode (n.fdiv 10)) (h : Fits c.mode (withTax n)) :
    table methods (k + 2) "total" [.int n] c st = (.ok (.int (withTax n)), st) := by
  refine table_call_pure { st with env := [("n", .int n)] } (m := TaxMethod.«total») (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 1)) TaxMethod.«total».body c { st with env := [("n", .int n)] } = _
  rw [TaxMethod.Code.«total_eq»]
  simp [TaxMethod.Code.«total», rubym, Env.lookup, List.lookup, with_tax_call n k c _ hd h]

/-- **足した額の10倍は `n` 以下で、差は 10 より小さい**（端数は、払う人に有利に切り捨てる）。 -/
theorem tax_bounds (n : Int) : 10 * (withTax n - n) ≤ n ∧ n < 10 * (withTax n - n) + 10 := by
  have e : n.fdiv 10 = n / 10 := Int.fdiv_eq_ediv_of_nonneg n (by decide)
  simp only [withTax, e]; omega

end SpinelSem.Specs.TaxMethod
