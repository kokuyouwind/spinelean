import SpinelSem.SpecSupport
import SpinelSem.FromRuby.MeterReading
import SpinelSem.ExcLemmas

/-!
# tests/programs/meter_reading.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`MeterReading.Code.<メソッド名>`）と、
それが評価器と一致すること（`MeterReading.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/MeterReading.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.MeterReading

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/meter_reading.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel MeterReading.program =
      { stdout := "40\n21\n-2\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 動かすときに決まる名前の呼び出し

`meter.send(name)` は、名前が Symbol でも String でも、その名前のメソッドを呼ぶ（docs/decisions/2026-12-27-runtime-calls.md）。
-/

/-- このファイルのメソッドの表 -/
abbrev ms : Methods := MeterReading.«Meter».toMethods ++ [MeterReading.«read»]

/-- `@n` が `i` の `Meter`。 -/
abbrev meter (i : Int) : Value := .obj "Meter" [("@n", .int i)]

/-- 掛け算と足し算の結果が、そのモードで例外にならない範囲にある。 -/
def Fits (mode : IntMode) (n : Int) : Prop := mode = .cruby ∨ inInt64 n = true

theorem checkArgs_fits {mode : IntMode} {n : Int} (op : String) (args : List Int) (h : Fits mode n) :
    mode.checkArgs op args n = .ok (.int n) := by
  rcases h with h | h
  · subst h; exact checkArgs_cruby ..
  · have h' : int64Ok n = true := by simpa using h
    unfold IntMode.checkArgs
    split
    · unfold IntMode.check; exact ite_eq_left h'
    · rfl

theorem isA_str (H : Heap) (s : String) : isAVH H (.str s) "Symbol" = false ∧ isAVH H (.str s) "String" = true := by
  rw [isAVH_reserved H _ (by decide), isAVH_reserved H _ (by decide)]; exact ⟨rfl, rfl⟩

theorem isA_sym (H : Heap) (s : String) : isAVH H (.sym s) "Symbol" = true := by
  rw [isAVH_reserved H _ (by decide)]; rfl

theorem sym_to_s (call : Callee) (s : String) (c : Ctx) (st : St) :
    dispatch call (.sym s) "to_s" [] c st = (.ok (.str s), st) := by
  simp [dispatch, dispatchO, primSendO, runtimeName, evalSend, liftE]

/-- `meter.doubled` は `@n * 2`。 -/
theorem doubled_run (k : Nat) (i : Int) (c : Ctx) (st : St) (h : Fits c.mode (i * 2)) :
    table ms (k + 1) (methodKey "Meter" "doubled") [meter i] c st = (.ok (.int (i * 2)), st) := by
  refine table_call (m := { name := methodKey "Meter" "doubled", params := [selfKey], body := MeterReading.Meter.«doubled».body })
    (st2 := { st with env := [(selfKey, meter i)] }) rfl rfl ?_
  rw [MeterReading.Code.Meter.«doubled_eq»]
  have hr : curRef [(selfKey, meter i)] = none := rfl
  have hv : evalIvar [(selfKey, meter i)] "@n" = .ok (.int i) := rfl
  simp [MeterReading.Code.Meter.«doubled», rubym, ivar, ivarO, hr, hv, lit_run, liftE, bindO, evalBinOp, intBinOp, checkArgs_fits _ _ h]

/-- `meter.raised` は `@n + 1`。 -/
theorem raised_run (k : Nat) (i : Int) (c : Ctx) (st : St) (h : Fits c.mode (i + 1)) :
    table ms (k + 1) (methodKey "Meter" "raised") [meter i] c st = (.ok (.int (i + 1)), st) := by
  refine table_call (m := { name := methodKey "Meter" "raised", params := [selfKey], body := MeterReading.Meter.«raised».body })
    (st2 := { st with env := [(selfKey, meter i)] }) rfl rfl ?_
  rw [MeterReading.Code.Meter.«raised_eq»]
  have hr : curRef [(selfKey, meter i)] = none := rfl
  have hv : evalIvar [(selfKey, meter i)] "@n" = .ok (.int i) := rfl
  simp [MeterReading.Code.Meter.«raised», rubym, ivar, ivarO, hr, hv, lit_run, liftE, bindO, evalBinOp, intBinOp, checkArgs_fits _ _ h]

/-- **`read(meter, name)` は、名前が `doubled` なら（Symbol でも String でも）`@n * 2` を返す**（どちらのモードでも、結果が範囲に収まるなら）。
状態は変わらない。 -/
theorem read_doubled (k : Nat) (i : Int) (name : Value) (hn : name = .str "doubled" ∨ name = .sym "doubled") (c : Ctx) (st : St)
    (h : Fits c.mode (i * 2)) : table ms (k + 2) "read" [meter i, name] c st = (.ok (.int (i * 2)), st) := by
  refine table_call (m := MeterReading.«read»)
    (st2 := { st with env := [("__sr_3", .str "doubled"), ("__sr_2", name), ("__sr_1", meter i), ("meter", meter i), ("name", name)] }) rfl rfl ?_
  rw [MeterReading.Code.«read_eq»]
  have hd := fun s => doubled_run k i c s h
  rcases hn with rfl | rfl <;>
    simp [MeterReading.Code.«read», MeterReading.«read», rubym, isAM_run, isA_str, isA_sym, sym_to_s, strLit, evalStr, Env.lookup_cons, Env.set, Value.truthy, liftE, evalBinOp, hd]

/-- **`read(meter, name)` は、名前が `raised` なら `@n + 1` を返す**。 -/
theorem read_raised (k : Nat) (i : Int) (name : Value) (hn : name = .str "raised" ∨ name = .sym "raised") (c : Ctx) (st : St)
    (h : Fits c.mode (i + 1)) : table ms (k + 2) "read" [meter i, name] c st = (.ok (.int (i + 1)), st) := by
  refine table_call (m := MeterReading.«read»)
    (st2 := { st with env := [("__sr_3", .str "raised"), ("__sr_2", name), ("__sr_1", meter i), ("meter", meter i), ("name", name)] }) rfl rfl ?_
  rw [MeterReading.Code.«read_eq»]
  have hd := fun s => raised_run k i c s h
  rcases hn with rfl | rfl <;>
    simp [MeterReading.Code.«read», MeterReading.«read», rubym, isAM_run, isA_str, isA_sym, sym_to_s, strLit, evalStr, Env.lookup_cons, Env.set, Value.truthy, liftE, evalBinOp, hd]

end SpinelSem.Specs.MeterReading
