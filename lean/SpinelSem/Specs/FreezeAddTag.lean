import SpinelSem.SpecSupport
import SpinelSem.FromRuby.FreezeAddTag
import SpinelSem.FrozenLemmas
import SpinelSem.HeapLemmas
import SpinelSem.ShowLemmas

/-!
# tests/programs/freeze_add_tag.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FreezeAddTag.Code.<メソッド名>`）と、
それが評価器と一致すること（`FreezeAddTag.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FreezeAddTag.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FreezeAddTag

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/freeze_add_tag.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FreezeAddTag.program =
      { stdout := "can't modify frozen Array: [1, 2, 3]\n[1, 2, 3]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- **凍結した配列を渡した `add_tag(tags, t)`**: 配列の表示が `s` なら、どの `t` でも FrozenError で止まり、配列も出力も変数も、
呼び出しの前と同じ。 -/
theorem add_tag_frozen_call (ms : Methods) (hf : ms.find? "add_tag" = some FreezeAddTag.«add_tag») (a : Nat) (xs : List Value)
    (b : Bool) (t : Value) (s : String) (k : Nat) (c : Ctx) (st : St) (ha : st.heap[a]? = some (.frozen (.arr xs) b))
    (hs : inspectTop? (heapThaw st.heap) (.ref "Array" a) = some s) :
    table ms (k + 2) "add_tag" [.ref "Array" a, t] c st =
      (.error (.exc "FrozenError" ("can't modify frozen Array: " ++ s)), st) := by
  have he : frozenErr st.heap (.ref "Array" a) = .exc "FrozenError" ("can't modify frozen Array: " ++ s) := by
    simp [frozenErr, frozenInspect?, hs, Value.className, toString]
  have h := table_call_error (k := k + 1) (c := c) (st := st) (m := FreezeAddTag.«add_tag») (vs := [.ref "Array" a, t])
    (st2 := { st with env := [("tags", .ref "Array" a), ("t", t)] })
    (e := .exc "FrozenError" ("can't modify frozen Array: " ++ s)) hf rfl (by
      rw [FreezeAddTag.Code.«add_tag_eq», ← he]
      simp only [FreezeAddTag.Code.«add_tag», FreezeAddTag.«add_tag», RubyM.bind_run, var_run, bindO_ok, List.zip_cons_cons,
        List.zip_nil_left, Env.lookup_cons, ite_true, dispatch_array]
      exact arr_push_frozen (st := { st with env := [("tags", .ref "Array" a), ("t", t)] }) ha _)
  rw [h]
  rfl

/-- 整数の配列 `ns` なら、メッセージは `can't modify frozen Array: [n, ...]`。 -/
theorem add_tag_frozen_ints (ms : Methods) (hf : ms.find? "add_tag" = some FreezeAddTag.«add_tag») (a : Nat) (ns : List Int)
    (b : Bool) (t : Value) (k : Nat) (c : Ctx) (st : St) (ha : st.heap[a]? = some (.frozen (.arr (ints ns)) b)) :
    table ms (k + 2) "add_tag" [.ref "Array" a, t] c st =
      (.error (.exc "FrozenError" ("can't modify frozen Array: " ++ intsShow ns)), st) :=
  add_tag_frozen_call ms hf a _ b t _ k c st ha (inspectTop_ints (arrGet_thaw ha))

/-- **凍結していない配列を渡した `add_tag(tags, t)`**: `t` を末尾に足して、その配列を返す。 -/
theorem add_tag_call (ms : Methods) (hf : ms.find? "add_tag" = some FreezeAddTag.«add_tag») (a : Nat) (xs : List Value)
    (t : Value) (k : Nat) (c : Ctx) (st : St) (ha : arrGet st.heap a = some xs) :
    table ms (k + 2) "add_tag" [.ref "Array" a, t] c st = (.ok (.ref "Array" a), st.setHeap a (.arr (xs ++ [t]))) := by
  have h := table_call (k := k + 1) (c := c) (st := st) (m := FreezeAddTag.«add_tag») (vs := [.ref "Array" a, t])
    (st2 := { st with env := [("tags", .ref "Array" a), ("t", t)], heap := st.heap.set a (.arr (xs ++ [t])) })
    (v := .ref "Array" a) hf rfl (by
      rw [FreezeAddTag.Code.«add_tag_eq»]
      simp only [FreezeAddTag.Code.«add_tag», FreezeAddTag.«add_tag», RubyM.bind_run, var_run, bindO_ok, List.zip_cons_cons,
        List.zip_nil_left, Env.lookup_cons, ite_true, dispatch_array]
      simp [arraySendO, ha, St.setHeap])
  rw [h]
  rfl

end SpinelSem.Specs.FreezeAddTag
