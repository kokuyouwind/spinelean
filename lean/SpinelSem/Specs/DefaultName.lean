import SpinelSem.SpecSupport
import SpinelSem.FromRuby.DefaultName
import SpinelSem.ObjectIdentityLemmas

/-!
# tests/programs/default_name.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`DefaultName.Code.<メソッド名>`）と、
それが評価器と一致すること（`DefaultName.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/DefaultName.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.DefaultName

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/default_name.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel DefaultName.program =
      { stdout := "true\nfalse\ntrue\nfalse\n\"a2!?\"\n\"a2\"\ncan't modify frozen String: \"lit\"\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- **名前がないとき（`guest_name?(nil)`）**: いつも true。変えるのは、中身の同じ凍結した String の表に `"guest"` を（まだなければ）足すこと
だけ。`hw` は、表がおかしくなっていないこと。 -/
theorem guest_name_nil (ms : Methods) (hf : ms.find? "guest_name?" = some DefaultName.«guest_name?») (k : Nat) (c : Ctx) (st : St)
    (hw : FstrOk st.heap) :
    table ms (k + 2) "guest_name?" [.nil] c st = (.ok (.bool true), (internO "guest" st).2) := by
  obtain ⟨a, new, hi, ha, _, _⟩ := internO_ok "guest" hw
  have h := table_call (k := k + 1) (c := c) (st := st) (m := DefaultName.«guest_name?») (vs := [.nil])
    (st2 := { st with env := [("shown", .ref "String" a), ("name", .nil)], heap := st.heap ++ new })
    (v := .bool true) hf rfl (by
      rw [DefaultName.Code.«guest_name?_eq»]
      simp [DefaultName.Code.«guest_name?», DefaultName.«guest_name?», rubym, orM, strLit, evalStr, dispatch, conv_fstr, Value.truthy, Env.set]
      rw [hi { st with env := [("name", .nil)] } rfl]
      exact conv_frozen_fstr c.mode (st := { st with env := [("shown", .ref "String" a), ("name", .nil)], heap := st.heap ++ new }) ha)
  rw [h, hi st rfl]

/-- **凍結していない String を渡したとき**: いつも false。状態は変えない。
`hd` は、`String` という名前の Data のクラスがないこと。 -/
theorem guest_name_given (ms : Methods) (hf : ms.find? "guest_name?" = some DefaultName.«guest_name?») (a : Nat) (s : String)
    (k : Nat) (c : Ctx) (st : St) (ha : st.heap[a]? = some (.strBuf s))
    (hd : isDataH st.heap "String" = false) :
    table ms (k + 2) "guest_name?" [.ref "String" a] c st = (.ok (.bool false), st) := by
  have h := table_call (k := k + 1) (c := c) (st := st) (m := DefaultName.«guest_name?») (vs := [.ref "String" a])
    (st2 := { st with env := [("shown", .ref "String" a), ("name", .ref "String" a)] })
    (v := .bool false) hf rfl (by
      rw [DefaultName.Code.«guest_name?_eq»]
      simp [DefaultName.Code.«guest_name?», DefaultName.«guest_name?», rubym, orM, bindO, strLit, evalStr, liftE, dispatch, dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO, frozenQO, Value.truthy, Env.set, ha, hd, show "String" ∉ neverFrozen by decide])
  rw [h]

end SpinelSem.Specs.DefaultName
