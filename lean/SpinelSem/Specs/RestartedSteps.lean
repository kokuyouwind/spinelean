import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RestartedSteps
import SpinelSem.ClassWorldLemmas

/-!
# tests/programs/restarted_steps.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RestartedSteps.Code.<メソッド名>`）と、
それが評価器と一致すること（`RestartedSteps.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RestartedSteps.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RestartedSteps

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/restarted_steps.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RestartedSteps.program =
      { stdout := "[6, 10]\n4\n9\ntrue\nfalse\nObject\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
`initialize` の呼び直しは、新しいオブジェクトを作らず、同じ番地の中身を書き換える。前提 `hw` は、`Step` という名前の Struct を作っていないこと。

- `restart_sets`: `restart(n)` は `@n` だけを `n` にし、ほかは何も変えない
- `n_after_restart`: その後の `n` は、前の値によらず、渡した値
-/

/-- `run_on` を定義した後のメソッド表。 -/
def methods : Methods :=
  RestartedSteps.«run_on» :: RestartedSteps.«Twice».methodsIn (RestartedSteps.«Step».methodsIn []) ++ RestartedSteps.«Step».methodsIn []

/-- 呼び直しで動く本体。`%alloc` は、もうヒープにあるオブジェクトをそのまま返す。 -/
def again : MethodDef where
  name := "Step#initialize"
  params := ["%ctor", "n"]
  body := .seq (.assign "%ctor" (.send (.var "%ctor") "%alloc" [])) (.ivarSet "@n" (.var "n"))

/-- `send` の行き先を決める所は、`initialize` を呼び直しの本体にする。 -/
theorem nested_again (a : Nat) (v : Value) (st : St) : nestedSend? methods st "Step" (.ref "Step" a) [.sym "initialize", v] =
    some (.inr (again, [.ref "Step" a, v])) := by
  with_unfolding_all rfl

/-- `o.__send__(:initialize, v)` は、呼び直しの本体を `o` で動かす。 -/
theorem introspect_again (a : Nat) (v : Value) (st : St) (hw : hashObjKeyOk st.heap "Step" = true) :
    objIntrospect methods "Step#__send__" [.ref "Step" a, .sym "initialize", v] st =
      some (.inr (again, [.ref "Step" a, v])) := by
  unfold objIntrospect
  have h1 : ¬ (methodKey "Step" "__send__" = methodKey "Step" digOn) := by decide
  have h2 : ¬ (methodKey "Step" "__send__" = methodKey "Step" "respond_to?") := by decide
  have h3 : "Step#__send__" = methodKey "Step" "__send__" := by decide
  have hc : (Value.ref "Step" a).className = "Step" := rfl
  simp only [hc, h3, ite_eq_right h1, hw, Bool.not_true, Bool.false_eq_true, ite_false, ite_eq_right h2, true_or, ite_true]
  with_unfolding_all rfl

/-- **`o.__send__(:initialize, v)` は、同じオブジェクトの `@n` だけを `v` にして、`v` を返す**。 -/
theorem send_initialize (a : Nat) (v : Value) (k : Nat) (c : Ctx) (st : St) {fs : List (String × Value)} (hw : hashObjKeyOk st.heap "Step" = true)
    (hf : st.heap[a]? = some (.fields fs)) :
    dispatch (table methods (k + 1)) (.ref "Step" a) "__send__" [.sym "initialize", v] c st =
      (.ok v, { st with heap := st.heap.set a (.fields (Env.ivarUpd fs "@n" v)) }) := by
  have h : dispatch (table methods (k + 1)) (.ref "Step" a) "__send__" [.sym "initialize", v] c st =
      table methods (k + 1) "Step#__send__" [.ref "Step" a, .sym "initialize", v] c st := rfl
  have h1 : methods.find? "Step#__send__" = none := by with_unfolding_all rfl
  have h2 : blockTarget? methods "Step#__send__" = none := by with_unfolding_all rfl
  have h3 : procArgTarget? methods "Step#__send__" = none := by with_unfolding_all rfl
  have h4 : builtinEnumTarget? "Step#__send__" = none := by with_unfolding_all rfl
  have h5 : "Step#__send__" ≠ procCallName := by decide
  have h6 : worldHook? methods "Step#__send__" [.ref "Step" a, .sym "initialize", v] st = none :=
    worldHook?_none (by decide) (by decide) (by decide)
  rw [h, table_succ]
  simp only [invokeO, h1, h2, h3, h4, h6, introspect_again a v st hw, ite_eq_right h5]
  have hb : denote (table methods k) again.body c { st with env := again.params.zip [.ref "Step" a, v] } =
      (.ok v, { st with env := [("%ctor", .ref "Step" a), ("n", v)], heap := st.heap.set a (.fields (Env.ivarUpd fs "@n" v)) }) := by
    simp only [again, denote_unfold]
    simp [rubym, dispatch, dispatchO, allocName, Env.lookup_cons]
    exact ivarSetO_ref (fs := fs) (by rfl) (by simp [fieldsGet, hf]) "@n" v
  have hp : again.body.hasProcRet = false := by no_proc_ret
  have hr : again.rest = none := rfl
  have hl : again.params.length = 2 := rfl
  simp [invokeDefO, hb, hp, hr, hl]

/-- **`restart(n)` は `@n` だけを `n` にする**。 -/
theorem restart_sets (a : Nat) (v : Value) (k : Nat) (c : Ctx) (st : St) {fs : List (String × Value)}
    (hw : hashObjKeyOk st.heap "Step" = true) (hf : st.heap[a]? = some (.fields fs)) :
    table methods (k + 2) "Step#restart" [.ref "Step" a, v] c st =
      (.ok v, { st with heap := st.heap.set a (.fields (Env.ivarUpd fs "@n" v)) }) := by
  let S : St := { st with env := [("self", .ref "Step" a), ("n", v)] }
  rw [table_call (m := { RestartedSteps.Step.«restart» with name := "Step#restart", params := ["self", "n"] })
    (st2 := { S with heap := st.heap.set a (.fields (Env.ivarUpd fs "@n" v)) }) (by with_unfolding_all rfl) rfl ?_ rfl]
  show denote (table methods (k + 1)) RestartedSteps.Step.«restart».body c S = _
  rw [RestartedSteps.Code.Step.«restart_eq»]
  have h := send_initialize a v k c S hw hf
  simp only [S] at h
  with_unfolding_all exact h

/-- **呼び直した後の `n` は、渡した値**。前の `@n` にはよらない。 -/
theorem n_after_restart (a : Nat) (v : Value) (k : Nat) (c : Ctx) (st : St) {fs : List (String × Value)}
    (hf : st.heap[a]? = some (.fields fs)) :
    let st' : St := { st with heap := st.heap.set a (.fields (Env.ivarUpd fs "@n" v)) }
    table methods (k + 1) "Step#n" [.ref "Step" a] c st' = (.ok v, st') := by
  intro st'
  have hg : fieldsGet (st.heap.set a (.fields (Env.ivarUpd fs "@n" v))) a = some (Env.ivarUpd fs "@n" v) := by
    have : a < st.heap.length := (List.getElem?_eq_some_iff.1 hf).1
    simp [fieldsGet, this]
  rw [table_call (m := { RestartedSteps.Step.«n» with name := "Step#n", params := ["self"] })
    (st2 := { st' with env := [("self", .ref "Step" a)] }) (by with_unfolding_all rfl) rfl ?_ rfl]
  show denote (table methods k) RestartedSteps.Step.«n».body c { st' with env := [("self", .ref "Step" a)] } = _
  rw [RestartedSteps.Code.Step.«n_eq»]
  have h := ivarO_ref (st := { st' with env := [("self", .ref "Step" a)] }) (r := a) (by rfl) hg "@n"
  rw [show Env.lookup (Env.ivarUpd fs "@n" v) "@n" = v from Env.lookup_put_self _ _ _] at h
  exact h
end SpinelSem.Specs.RestartedSteps
