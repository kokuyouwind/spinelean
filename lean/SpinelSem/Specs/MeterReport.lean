import SpinelSem.SpecSupport
import SpinelSem.FromRuby.MeterReport

/-!
# tests/programs/meter_report.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`MeterReport.Code.<メソッド名>`）と、
それが評価器と一致すること（`MeterReport.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/MeterReport.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.MeterReport

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/meter_report.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel MeterReport.program =
      { stdout := "0x012c\n000000\n0x0fff\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 読み取り値は、いつも 0〜4095

`line` は、`Meter#reading` の値を `%#06x`（`0x` をつけた4桁の16進）で表示する。`reading_spec` は、どの整数 `raw` についても
`reading` が `raw` を 0〜4095 に収めた値を返すこと。`clamped_range` は、その値が16進で3桁までに入ること。
-/

/-- `raw` を 0〜4095 に収めた値。 -/
def clamped (raw : Int) : Int := if raw < 0 then 0 else if 4095 < raw then 4095 else raw

/-- 収めた値は、16進で3桁までに入る。 -/
theorem clamped_range (raw : Int) : 0 ≤ clamped raw ∧ clamped raw < 16 ^ 3 := by
  unfold clamped
  split
  · omega
  · split <;> omega

/-- `Meter` のメソッド。 -/
def methods : Methods := MeterReport.«Meter».toMethods

/-- **どの整数 `raw` についても、`Meter.new(raw).reading` は `raw` を 0〜4095 に収めた値**。CRuby モードと Spinel モードで同じ。 -/
theorem reading_spec (raw : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 2) "Meter#reading" [.obj "Meter" [("@raw", .int raw)]] c st = (.ok (.int (clamped raw)), st) := by
  refine table_call_pure { st with env := [(selfKey, .obj "Meter" [("@raw", .int raw)])] }
    (m := ClassMember.toMethod "Meter" (.defn MeterReport.Meter.«reading»)) rfl rfl ?_ rfl rfl
  have h : ∀ st, dispatch (table methods (k + 1)) (.obj "Meter" [("@raw", .int raw)]) "raw" [] c st = (.ok (.int raw), st) := fun _ => rfl
  have hs : ∀ env, evalSelf ((selfKey, .obj "Meter" [("@raw", .int raw)]) :: env) = .ok (.obj "Meter" [("@raw", .int raw)]) := fun _ => rfl
  change denote _ MeterReport.Meter.«reading».body c { st with env := [(selfKey, .obj "Meter" [("@raw", .int raw)])] } = _
  rw [MeterReport.Code.Meter.«reading_eq»]
  by_cases h0 : raw < 0
  · simp [MeterReport.Code.Meter.«reading», rubym, selfVal, h, hs, evalBinOp_lt, clamped, h0, binopM_int]
  · by_cases h1 : 4095 < raw <;> simp [MeterReport.Code.Meter.«reading», rubym, selfVal, h, hs, evalBinOp_lt, evalBinOp_gt, clamped, h0, h1, binopM_int]

end SpinelSem.Specs.MeterReport
