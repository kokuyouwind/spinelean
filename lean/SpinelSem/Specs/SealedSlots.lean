import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SealedSlots
import SpinelSem.FrozenLemmas

/-!
# tests/programs/sealed_slots.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output_cruby`・`program_output_spinel`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SealedSlots.Code.<メソッド名>`）と、
それが評価器と一致すること（`SealedSlots.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SealedSlots.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SealedSlots

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/sealed_slots.rb 全体の出力**（CRuby モード） -/
theorem program_output_cruby :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram .cruby fuel SealedSlots.program =
      { stdout := "IndexError: index -9 too small for array; minimum: -3\nIndexError: index -4 too small for array; minimum: -3\nFrozenError: can't modify frozen Array: [\"ann\", \"bob\", \"cid\"]\nFrozenError: can't modify frozen Array: [\"ann\", \"bob\", \"cid\"]\nFrozenError: can't modify frozen Array: [\"ann\", \"bob\", \"cid\"]\nFrozenError: can't modify frozen Array: [\"ann\", \"bob\", \"cid\"]\nFrozenError: can't modify frozen Array: [\"ann\", \"bob\", \"cid\"]\nFrozenError: can't modify frozen Array: [\"ann\", \"bob\", \"cid\"]\nIndexError: index -2 too small for array; minimum: -1\nok\n[\"ann\", \"bob\", \"cid\"]\n", error := none } :=
  program_output_of_run (F := 100) (by run_output) (by simp)

/-- **tests/programs/sealed_slots.rb 全体の出力**（Spinel モード。CRuby モードと違う） -/
theorem program_output_spinel :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram .spinel fuel SealedSlots.program =
      { stdout := "FrozenError: can't modify frozen Array: [\"ann\", \"bob\", \"cid\"]\nFrozenError: can't modify frozen Array: [\"ann\", \"bob\", \"cid\"]\nFrozenError: can't modify frozen Array: [\"ann\", \"bob\", \"cid\"]\nFrozenError: can't modify frozen Array: [\"ann\", \"bob\", \"cid\"]\nFrozenError: can't modify frozen Array: [\"ann\", \"bob\", \"cid\"]\nFrozenError: can't modify frozen Array: [\"ann\", \"bob\", \"cid\"]\nFrozenError: can't modify frozen Array: [\"ann\", \"bob\", \"cid\"]\nFrozenError: can't modify frozen Array: [\"ann\", \"bob\", \"cid\"]\nIndexError: index -2 too small for array; minimum: -1\nok\n[\"ann\", \"bob\", \"cid\"]\n", error := none } :=
  program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
凍結した配列 `slots` を渡した `place(slots, i, name)` は、どの中身・どの `name` でも、状態を変えずに例外で止まる。どの例外かは添字で決まる。

- `place_low`: `i` が先頭より前（`i < -長さ`）なら、CRuby では IndexError。凍結より先に添字を調べる
- `place_in`: `i` が配列の中を指すなら FrozenError（CRuby と Spinel で同じ）

前提 `-(2^62) ≤ i` は、CRuby が小さい整数だけを近道（`vm_opt_aset`）で扱うことによる。それより小さい添字では、凍結が先になる。
-/

/-- **先頭より前の添字は、凍結した配列でも IndexError**（CRuby モード）。 -/
theorem place_low (ms : Methods) (hf : ms.find? "place" = some SealedSlots.«place») (a : Nat) (xs : List Value) (b : Bool)
    (i : Int) (name : Value) (k : Nat) (c : Ctx) (st : St) (hc : c.mode = .cruby) (ha : st.heap[a]? = some (.frozen (.arr xs) b))
    (hlo : -(2 ^ 62) ≤ i) (hi : i < -(xs.length : Int)) :
    table ms (k + 2) "place" [.ref "Array" a, .int i, name] c st =
      (.error (.exc "IndexError" s!"index {i} too small for array; minimum: {-(xs.length : Int)}"), st) := by
  have h := table_call_error (k := k + 1) (c := c) (st := st) (m := SealedSlots.«place») (vs := [.ref "Array" a, .int i, name])
    (st2 := { st with env := [("slots", .ref "Array" a), ("i", .int i), ("name", name)] })
    (e := .exc "IndexError" s!"index {i} too small for array; minimum: {-(xs.length : Int)}") hf rfl (by
      rw [SealedSlots.Code.«place_eq»]
      simp [SealedSlots.Code.«place», SealedSlots.«place», RubyM.bind_run, var_run, bindO_ok, Env.lookup_cons, dispatch_array, hc]
      exact arr_set_frozen_low (st := { st with env := [("slots", .ref "Array" a), ("i", .int i), ("name", name)] }) ha name hlo hi)
  rw [h]
  rfl

/-- **配列の中を指す添字は FrozenError。** -/
theorem place_in (ms : Methods) (hf : ms.find? "place" = some SealedSlots.«place») (a : Nat) (xs : List Value) (b : Bool)
    (i : Int) (name : Value) (s : String) (k : Nat) (c : Ctx) (st : St) (ha : st.heap[a]? = some (.frozen (.arr xs) b))
    (hs : inspectTop? (heapThaw st.heap) (.ref "Array" a) = some s) (hlo : -(xs.length : Int) ≤ i) (hi : i < xs.length) :
    table ms (k + 2) "place" [.ref "Array" a, .int i, name] c st =
      (.error (.exc "FrozenError" ("can't modify frozen Array: " ++ s)), st) := by
  have he : frozenErr st.heap (.ref "Array" a) = .exc "FrozenError" ("can't modify frozen Array: " ++ s) := by
    simp [frozenErr, frozenInspect?, hs, Value.className, toString]
  have h := table_call_error (k := k + 1) (c := c) (st := st) (m := SealedSlots.«place») (vs := [.ref "Array" a, .int i, name])
    (st2 := { st with env := [("slots", .ref "Array" a), ("i", .int i), ("name", name)] })
    (e := .exc "FrozenError" ("can't modify frozen Array: " ++ s)) hf rfl (by
      rw [SealedSlots.Code.«place_eq», ← he]
      simp [SealedSlots.Code.«place», SealedSlots.«place», RubyM.bind_run, var_run, bindO_ok, Env.lookup_cons, dispatch_array]
      exact arr_set_frozen_in (st := { st with env := [("slots", .ref "Array" a), ("i", .int i), ("name", name)] }) ha name hlo hi)
  rw [h]
  rfl

end SpinelSem.Specs.SealedSlots
