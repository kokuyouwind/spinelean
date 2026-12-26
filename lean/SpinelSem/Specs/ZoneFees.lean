import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ZoneFees

/-!
# tests/programs/zone_fees.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ZoneFees.Code.<メソッド名>`）と、
それが評価器と一致すること（`ZoneFees.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ZoneFees.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ZoneFees

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/zone_fees.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ZoneFees.program =
      { stdout := "860\n1260\nuninitialized constant Abroad::PER_KG\nuninitialized constant Express\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 値にしたクラスの定数 `zone::PER_KG`

読む前の書き換え（`harness/source_rewrite.rb` の `ValueConstantPass`、docs/decisions/2026-12-27-class-bodies.md）で、`zone::PER_KG` は
渡された値がどのクラスかを `==` で調べて、そのクラスから見える定数を読む形になる。

- `base_call`: `base(zone)` は、渡したクラス自身の `BASE` を返す
- `per_kilo_call`: `per_kilo(Zone)` と `per_kilo(Island)` は、どちらも `Zone` の `PER_KG` を返す（`Island` は上のクラスの定数を見る）
- `per_kilo_abroad`: `PER_KG` のない `Abroad` を渡すと NameError になる
-/

/-- このファイルのメソッド表。 -/
abbrev ms : Methods := [ZoneFees.«base», ZoneFees.«per_kilo»]

/-- 名前 D のクラスの値。 -/
theorem class_const (k : Nat) (D : String) (c : Ctx) (st : St) :
    dispatch (table ms k) .nil "%conv" [.str "%class_const", .str D] c st = (.ok (classVal D), st) := by
  with_unfolding_all rfl

/-- クラスの値どうしの `==` は、名前が同じか。 -/
theorem class_eq (a b : String) (c : Ctx) (st : St) : binop .eq (classVal a) (classVal b) c st = (.ok (.bool (decide (a = b))), st) := by
  simp [binop, binopO, evalBinOp, liftE, classVal, objEq, Except.map]

/-- **`base(zone)` は、渡したクラスの `BASE` を返す**。 -/
theorem base_call {C : String} (hC : C = "Zone" ∨ C = "Island" ∨ C = "Abroad") (k : Nat) (b : Value) (c : Ctx) (st : St)
    (hb : constGet st.heap (C ++ "::BASE") = some b) :
    table ms (k + 1) "base" [classVal C] c st = (.ok b, st) := by
  refine table_call (m := ZoneFees.«base») (st2 := { st with env := [("zone", classVal C)] }) rfl rfl ?_
  rw [ZoneFees.Code.«base_eq»]
  rcases hC with rfl | rfl | rfl <;>
    (simp at hb; simp [ZoneFees.Code.«base», ZoneFees.«base», rubym, Env.lookup_cons, class_const, class_eq, constM, constO, hb])

/-- **`per_kilo(Zone)` も `per_kilo(Island)` も、`Zone` の `PER_KG` を返す**。 -/
theorem per_kilo_call {C : String} (hC : C = "Zone" ∨ C = "Island") (k : Nat) (p : Value) (c : Ctx) (st : St)
    (hp : constGet st.heap "Zone::PER_KG" = some p) :
    table ms (k + 1) "per_kilo" [classVal C] c st = (.ok p, st) := by
  refine table_call (m := ZoneFees.«per_kilo») (st2 := { st with env := [("zone", classVal C)] }) rfl rfl ?_
  rw [ZoneFees.Code.«per_kilo_eq»]
  rcases hC with rfl | rfl <;>
    simp [ZoneFees.Code.«per_kilo», ZoneFees.«per_kilo», rubym, Env.lookup_cons, class_const, class_eq, constM, constO, hp]

/-- **`PER_KG` のない `Abroad` を渡すと NameError**。 -/
theorem per_kilo_abroad (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "per_kilo" [classVal "Abroad"] c st = (.error (.exc "NameError" "uninitialized constant Abroad::PER_KG"), st) := by
  refine table_call_error (m := ZoneFees.«per_kilo») (st2 := { st with env := [("zone", classVal "Abroad")] }) rfl rfl ?_
  rw [ZoneFees.Code.«per_kilo_eq»]
  simp [ZoneFees.Code.«per_kilo», ZoneFees.«per_kilo», rubym, Env.lookup_cons, class_const, class_eq, raiseCM, raiseCE, liftE]

end SpinelSem.Specs.ZoneFees
