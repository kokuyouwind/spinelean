import SpinelSem.ProcLemmas

/-!
# `instance_exec`・`instance_eval` の仕様の証明の補題

`o.instance_exec(vs, &p)` は、`harness/ast.rb` が `p.%exec(o, vs)` に読む。Proc の環境の self を `o` に替えて（`rebindSelf`）、
`p.call(vs)` と同じように本体を実行する。

- `dispatch_exec`: `p.%exec(o, vs)` は、self の印（`selfMark o`）をつけて Proc を呼ぶ
- `table_exec_call`: その呼び出しは、self を `o` に替えた環境に引数を束縛して本体を実行し、ローカル変数と `frames` を元に戻す
- `lookup_self_rebindSelf`・`lookup_rebindSelf`: 替えた後の環境で、self は `o`、ほかの変数は元のまま

docs/decisions/2026-12-24-instance-exec.md
-/

namespace SpinelSem

/-- Proc の `%exec` は、呼び出し先を名前 `procCallName` で、self の印と Proc を先頭の引数にして呼ぶ。 -/
theorem dispatch_exec {c : Ctx} {st : St} (call : Callee) (p : Nat) (s : Value) (vs : List Value) :
    dispatch call (.ref "Proc" p) "%exec" (s :: vs) c st = call procCallName (selfMark s :: .ref "Proc" p :: vs) c st := by
  simp [dispatch, dispatchO, procSendO, procCallAlias]

/-- 替えた後の環境の self は、替えた値。 -/
theorem lookup_self_rebindSelf (s : Value) (env : Env) : List.lookup selfKey (rebindSelf s env) = some s := by
  simp [rebindSelf]

/-- self と、作りかけのオブジェクト（`ctorKey`）のほかの変数は、替える前と同じ。 -/
theorem lookup_rebindSelf {x : String} (s : Value) (env : Env) (h1 : x ≠ selfKey) (h2 : x ≠ ctorKey) :
    List.lookup x (rebindSelf s env) = List.lookup x env := by
  have hx : (x == selfKey) = false := by simpa using h1
  simp only [rebindSelf, List.lookup_cons, hx]
  induction env with
  | nil => rfl
  | cons kv env ih =>
    obtain ⟨y, v⟩ := kv
    by_cases hy : y = selfKey ∨ y = ctorKey
    · have hxy : (x == y) = false := by
        rcases hy with rfl | rfl
        · exact hx
        · simpa using h2
      rw [List.filter_cons_of_neg (by rcases hy with rfl | rfl <;> simp), ih, List.lookup_cons, hxy]
    · have hy' := not_or.mp hy
      rw [List.filter_cons_of_pos (by simp [hy'.1, hy'.2]), List.lookup_cons, List.lookup_cons, ih]

/-- **`instance_exec` の呼び出し**: Proc の環境の self を `s` に替え、引数を束縛して本体を実行する（lambda でない Proc の場合）。 -/
theorem table_exec_call {ms : Methods} {k : Nat} {p : Nat} {ps : List String} {body : Expr} {env : Env} {s : Value}
    {ws : List Value} {c : Ctx} {st st2 : St} {v : Value}
    (hf : ms.find? procCallName = none) (hbt : blockTarget? ms procCallName = none)
    (hpt : procArgTarget? ms procCallName = none)
    (hh : st.heap[p]? = some (.proc false ps body env))
    (hb : denote (table ms k) body c { st with env := bindParams (rebindSelf s env) ps (yieldArgs ps ws st.heap) } = (.ok v, st2))
    (hp : body.hasProcRet = false := by no_proc_ret)
    (hr : procRest? ps = none := by no_proc_rest) :
    table ms (k + 1) procCallName (selfMark s :: .ref "Proc" p :: ws) c st =
      (.ok v, { st2 with env := st.env, frames := st.frames }) := by
  rw [table_succ]
  simp [invokeO, hf, hbt, hpt, invokeProcO, procCallO, hr, procApplyO, selfMark, hh, hb, hp]

end SpinelSem
