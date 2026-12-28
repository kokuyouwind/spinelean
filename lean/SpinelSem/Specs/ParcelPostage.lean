import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ParcelPostage
import SpinelSem.ExcLemmas

/-!
# tests/programs/parcel_postage.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ParcelPostage.Code.<メソッド名>`）と、
それが評価器と一致すること（`ParcelPostage.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ParcelPostage.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ParcelPostage

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/parcel_postage.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ParcelPostage.program =
      { stdout := "110\nexception class/object expected\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- `n` が 1000 以下なら、`postage(n)` は `n * 3 + 50` -/
theorem postage_call (n : Int) (h : n ≤ 1000) (k : Nat) (c : Ctx) (h3 : Fits c.mode (n * 3))
    (h50 : Fits c.mode (n * 3 + 50)) (st : St) :
    table [ParcelPostage.«postage»] (k + 1) "postage" [.int n] c st = (.ok (.int (n * 3 + 50)), st) := by
  refine table_call_pure { st with env := [("grams", .int n)] } (m := ParcelPostage.«postage») rfl rfl ?_ rfl
  rw [ParcelPostage.Code.«postage_eq»]
  have hp : ParcelPostage.«postage».params = ["grams"] := rfl
  have hn : ¬ (1000 < n) := by omega
  have l0 : Fits c.mode 1000 := fits_of_nonneg (by omega) (by omega)
  have l1 : Fits c.mode 3 := fits_of_nonneg (by omega) (by omega)
  have l2 : Fits c.mode 50 := fits_of_nonneg (by omega) (by omega)
  simp [rubym, ParcelPostage.Code.«postage», hp, lit_run l0, lit_run l1, lit_run l2, evalBinOp_gt, evalBinOp_mul h3,
    evalBinOp_add h50, hn]

/-- `n` が 1000 より大きければ、`postage(n)` は、`raise(limit: 1000)` の TypeError で終わる -/
theorem postage_over (n : Int) (h : 1000 < n) (k : Nat) (c : Ctx) (st : St) :
    (table [ParcelPostage.«postage»] (k + 1) "postage" [.int n] c st).1 =
      .error (.exc "TypeError" "exception class/object expected") := by
  rw [table_call_error (m := ParcelPostage.«postage») (st2 := { st with env := [("grams", .int n)] })
    (e := .exc "TypeError" "exception class/object expected") rfl rfl ?_]
  rw [ParcelPostage.Code.«postage_eq»]
  have hp : ParcelPostage.«postage».params = ["grams"] := rfl
  have l0 : Fits c.mode 1000 := fits_of_nonneg (by omega) (by omega)
  simp [rubym, ParcelPostage.Code.«postage», hp, lit_run l0, evalBinOp_gt, h, raiseCM_str]

end SpinelSem.Specs.ParcelPostage
