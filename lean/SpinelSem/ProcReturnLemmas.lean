import SpinelSem.ProcLemmas
import SpinelSem.ReturnLemmas

/-!
# BalasRuby 段階16: proc の `return` の行き先（呼び出しの印）の仕様の証明に使う補題

docs/decisions/2026-12-01-proc-return-home.md。本体に `return` を含む proc を書いたメソッドを呼ぶと、ヒープの末尾に
呼び出しの印 `HeapObj.home` を置き、その番地をローカル変数 `homeKey` に入れる（`withHomeO`）。proc の本体の `return v` は
`retHome 印 v` として伝わり、印の呼び出しが値 v で戻る。

- `table_call_home`: 印を置くメソッドの呼び出しを、本体の実行に書き換える（`_ok`・`_retHome`・`_ret` はその場合分け）
- `table_proc_call_ret`: proc の本体が `return v` で止まると、呼び出しは `procRetErr`（印があれば `retHome`）で止まる
- `procRetErr_home`: 印のある環境の proc の `return` は `retHome`
-/

namespace SpinelSem

/-- 印を置くメソッドの呼び出しは、印をヒープの末尾に置き、`homeKey` に入れて本体を実行する。 -/
theorem table_call_home {ms : Methods} {k : Nat} {f : String} {m : MethodDef} {vs : List Value} {c : Ctx} {st : St}
    (hf : ms.find? f = some m) (hl : m.params.length = vs.length) (hp : m.body.hasProcRet = true) :
    table ms (k + 1) f vs c st =
      match catchHomeO st.heap.length (catchRetO (denote (table ms k) m.body c
          { st with env := (homeKey, .ref homeClass st.heap.length) :: m.params.zip vs, heap := st.heap ++ [.home] })) with
      | (.ok v, st2) => (.ok v, { st2 with env := st.env, frames := st.frames })
      | (.error e, st2) => (.error e, excFix (fun s => { s with env := st.env, frames := st.frames }) e st2) := by
  rw [table_succ]
  simp only [invokeO, invokeDefO, hf, hl, hp, ite_true, withHomeO]
  rfl

/-- 印を置くメソッドの本体が値 `v` で終わるなら、呼び出しも `v` を返し、ローカル変数は元に戻る。 -/
theorem table_call_home_ok {ms : Methods} {k : Nat} {f : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st st2 : St} {v : Value} (hf : ms.find? f = some m) (hl : m.params.length = vs.length)
    (hp : m.body.hasProcRet = true)
    (hb : denote (table ms k) m.body c
      { st with env := (homeKey, .ref homeClass st.heap.length) :: m.params.zip vs, heap := st.heap ++ [.home] } =
        (.ok v, st2)) :
    table ms (k + 1) f vs c st = (.ok v, { st2 with env := st.env, frames := st.frames }) := by
  rw [table_call_home hf hl hp, hb]
  rfl

/-- 印を置くメソッドの本体が、その呼び出しの印への proc の `return v`（`retHome`）で止まるなら、呼び出しは `v` を返す。 -/
theorem table_call_home_retHome {ms : Methods} {k : Nat} {f : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st st2 : St} {v : Value} (hf : ms.find? f = some m) (hl : m.params.length = vs.length)
    (hp : m.body.hasProcRet = true)
    (hb : denote (table ms k) m.body c
      { st with env := (homeKey, .ref homeClass st.heap.length) :: m.params.zip vs, heap := st.heap ++ [.home] } =
        (.error (.retHome st.heap.length v), st2)) :
    table ms (k + 1) f vs c st = (.ok v, { st2 with env := st.env, frames := st.frames }) := by
  rw [table_call_home hf hl hp, hb]
  simp [catchRetO, catchHomeO]

/-- 印を置くメソッドの本体が `return v` で止まるなら、呼び出しは `v` を返す。 -/
theorem table_call_home_ret {ms : Methods} {k : Nat} {f : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st st2 : St} {v : Value} (hf : ms.find? f = some m) (hl : m.params.length = vs.length)
    (hp : m.body.hasProcRet = true)
    (hb : denote (table ms k) m.body c
      { st with env := (homeKey, .ref homeClass st.heap.length) :: m.params.zip vs, heap := st.heap ++ [.home] } =
        (.error (.ret v), st2)) :
    table ms (k + 1) f vs c st = (.ok v, { st2 with env := st.env, frames := st.frames }) := by
  rw [table_call_home hf hl hp, hb]
  rfl

/-- 印 `h` のある環境で作った proc の `return v` は、`retHome h v`。 -/
theorem procRetErr_home (h a : Nat) (E : Env) (v : Value) :
    procRetErr ((homeKey, .ref homeClass h) :: E) a v = .retHome h v := by
  simp [procRetErr, List.lookup]

/-- proc（lambda でない）の呼び出し: 本体が `return v` で止まると、`procRetErr`（作ったときの印があれば `retHome`）で止まる。 -/
theorem table_proc_call_ret {ms : Methods} {k : Nat} {p : Nat} {ps : List String} {body : Expr} {env : Env}
    {ws : List Value} {c : Ctx} {st st2 : St} {v : Value}
    (hf : ms.find? procCallName = none) (hbt : blockTarget? ms procCallName = none)
    (hpt : procArgTarget? ms procCallName = none)
    (hh : st.heap[p]? = some (.proc false ps body env))
    (hb : denote (table ms k) body c { st with env := bindParams env ps (yieldArgs ps ws st.heap) } = (.error (.ret v), st2))
    (hp : body.hasProcRet = false := by no_proc_ret) :
    table ms (k + 1) procCallName (.ref "Proc" p :: ws) c st = (.error (procRetErr env p v), st2) := by
  rw [table_succ]
  have hne : ∀ w, procRetErr env p v ≠ .next w := fun w h => by
    unfold procRetErr at h; split at h <;> cases h
  have hnb : ∀ w, procRetErr env p v ≠ .brk w := fun w h => by
    unfold procRetErr at h; split at h <;> cases h
  simp only [invokeO, invokeDefO, hf, hbt, hpt, ite_true, invokeProcO, hh, hp]
  simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false, and_false, withHomeO_false, hb, retToO_ret]
  have hnx : ∀ c m r, procRetErr env p v ≠ .exc c m r := fun c m r h => by
    unfold procRetErr at h; split at h <;> cases h
  generalize procRetErr env p v = E at hne hnb hnx
  cases E <;> first | rfl | (exfalso; exact hne _ rfl) | (exfalso; exact hnb _ rfl) | (exfalso; exact hnx _ _ _ rfl)

/-- `retHome` は `return`・`next`・`break` ではない。 -/
theorem retHome_ne_ret (h : Nat) (w : Value) : ∀ v, Error.retHome h w ≠ .ret v := fun _ e => by cases e
theorem retHome_ne_next (h : Nat) (w : Value) : ∀ v, Error.retHome h w ≠ .next v := fun _ e => by cases e
theorem retHome_ne_brk (h : Nat) (w : Value) : ∀ v, Error.retHome h w ≠ .brk v := fun _ e => by cases e

end SpinelSem
