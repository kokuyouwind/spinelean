import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ClampedLevel
import SpinelSem.ClassValueLemmas
import SpinelSem.HashEachRaiseLemmas
import SpinelSem.RestLemmas

/-!
# tests/programs/clamped_level.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ClampedLevel.Code.<メソッド名>`）と、
それが評価器と一致すること（`ClampedLevel.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ClampedLevel.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ClampedLevel

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/clamped_level.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ClampedLevel.program =
      { stdout := "40\n0\n100\n100\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 範囲に収めてから作る new

クラスが自分で定義する `new` は、読む前の書き換え（`harness/source_rewrite_own_new.rb`、docs/decisions/2026-12-24-own-new.md）で
`Level.__sr_new` という関数になり、その中の `super(v)` は組み込みの `new` の呼び出しになる。

- `new_call`: `Level.new(v)` は、`v` を 0 から 100 に収めた値を持つオブジェクトを返す
- `new_value_range`: どの整数を渡しても、できたオブジェクトの `value` は 0 以上 100 以下
- `new_value_of_mem`: 範囲の中の整数は、そのまま `value` になる
- `new_new`: できたオブジェクトの `value` で作り直すと、同じ値のオブジェクトになる
-/

/-- `value` が `v` の `Level`。 -/
abbrev level (v : Int) : Value := .obj "Level" [("@value", .int v)]
/-- `class Level` の後のメソッド表。 -/
abbrev methods : Methods := ClampedLevel.«Level».methodsIn []
/-- 0 から 100 に収めた値。 -/
def clamp (v : Int) : Int := if v < 0 then 0 else if v > 100 then 100 else v

/-- 組み込みの `new`（`super` の行き先）は、渡した値をそのまま `@value` にする。 -/
theorem super_new (v : Int) (k : Nat) (c : Ctx) (st : St) :
    newObj (table methods (k + 1)) "Level" [.int v] c st = (.ok (level v), st) := by
  refine newObj_of_body' (ms := methods) (cls := "Level") (m := ClampedLevel.Level.«initialize») (by kernel_rfl) rfl rfl ?_
  rw [ClampedLevel.Code.Level.«initialize_eq»]
  simp [ClampedLevel.Code.Level.«initialize», ClampedLevel.Level.«initialize», rubym, ctorKey, ivarSet, ivarSetO,
    curRef, setIvar, Env.set, Env.put, List.lookup]
  exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **`Level.new(v)` は、`v` を 0 から 100 に収めた `Level` を返す**。出力も、前からあるオブジェクトも変えない。 -/
theorem new_call (v : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 2) "Level.__sr_new" [.int v] c st = (.ok (level (clamp v)), st) := by
  refine table_call_pure { st with env := [("value", .int v)] }
    (m := { name := "Level.__sr_new", params := ["value"], body := ClampedLevel.Level.«self.__sr_new».body }) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 1)) ClampedLevel.Level.«self.__sr_new».body c { st with env := [("value", .int v)] } = _
  rw [ClampedLevel.Code.Level.«self.__sr_new_eq»]
  by_cases h0 : v < 0
  · simp [ClampedLevel.Code.Level.«self.__sr_new», rubym, Env.lookup_cons, evalBinOp, intBinOp, liftE, clamp, h0, super_new]
  · by_cases h1 : 100 < v <;>
      simp [ClampedLevel.Code.Level.«self.__sr_new», rubym, Env.lookup_cons, evalBinOp, intBinOp, liftE, clamp, h0, h1, super_new]

/-- **どの整数を渡しても、`value` は 0 以上 100 以下**。 -/
theorem new_value_range (v : Int) : 0 ≤ clamp v ∧ clamp v ≤ 100 := by
  unfold clamp; split <;> (try split) <;> omega

/-- **範囲の中の整数は、そのまま `value` になる**。 -/
theorem new_value_of_mem {v : Int} (h0 : 0 ≤ v) (h1 : v ≤ 100) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 2) "Level.__sr_new" [.int v] c st = (.ok (level v), st) := by
  have : clamp v = v := by unfold clamp; split <;> (try split) <;> omega
  rw [new_call, this]

/-- **できたオブジェクトの `value` で作り直しても、値は変わらない**。 -/
theorem new_new (v : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 2) "Level.__sr_new" [.int (clamp v)] c st = table methods (k + 2) "Level.__sr_new" [.int v] c st := by
  rw [new_value_of_mem (new_value_range v).1 (new_value_range v).2, new_call]

end SpinelSem.Specs.ClampedLevel
