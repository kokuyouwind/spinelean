import SpinelSem.StringLemmas

/-!
# 段階3: 値オブジェクトを使う仕様の証明の補題

- `attr_reader` のメソッドの呼び出しは、インスタンス変数の値を返す（`table_reader`、`dispatch_reader`）
- `C.new(...)` は、initialize の本体を作りかけのオブジェクト `%ctor` とともに実行し、最後の `%ctor` を返す（`table_ctor`）
- インスタンス変数の読み書き（`ivar_run`・`ivarSet_run`）と、値オブジェクトの `==`（`evalBinOp_eq_obj_nil` など）

docs/decisions/2026-11-30-value-object.md
-/

namespace SpinelSem

section Run
variable {c : Ctx} {st : St}

theorem selfVal_run_self (v : Value) (env : Env) (out : List String) (h : List.lookup selfKey env = some v) :
    selfVal c { env, out } = (.ok v, { env, out }) := by
  simp [selfVal, evalSelf, h, liftE]

theorem ivar_run_of (x : String) {fs : List (String × Value)} (h : curFields st.env = some fs) :
    ivar x c st = (.ok (Env.lookup fs x), st) := by
  simp [ivar, evalIvar, h, liftE]

theorem ivarSet_run_of (x : String) (v : Value) {cls : String} {fs : List (String × Value)}
    (h : List.lookup ctorKey st.env = some (.obj cls fs)) :
    ivarSet x v c st = (.ok v, { st with env := st.env.set ctorKey (.obj cls (Env.set fs x v)) }) := by
  simp [ivarSet, ivarSetO, setIvar, h]

end Run

/-- 値オブジェクトと nil の `==` は false（同一性を見ずに決まる）。 -/
@[simp] theorem evalBinOp_eq_obj_nil (m : IntMode) (cls : String) (fs : List (String × Value)) :
    evalBinOp m .eq (.obj cls fs) .nil = .ok (.bool false) := by
  simp [evalBinOp]

@[simp] theorem evalBinOp_eq_nil_nil (m : IntMode) : evalBinOp m .eq .nil .nil = .ok (.bool true) := by
  simp [evalBinOp]

@[simp] theorem evalBinOp_ne_obj_nil (m : IntMode) (cls : String) (fs : List (String × Value)) :
    evalBinOp m .ne (.obj cls fs) .nil = .ok (.bool true) := by
  simp [evalBinOp]

@[simp] theorem evalBinOp_ne_nil_nil (m : IntMode) : evalBinOp m .ne .nil .nil = .ok (.bool false) := by
  simp [evalBinOp]

@[simp] theorem curFields_ctor (cls : String) (fs : List (String × Value)) (env : Env) :
    curFields ((ctorKey, .obj cls fs) :: env) = some fs := by
  simp [curFields, List.lookup]

theorem curFields_self (cls : String) (fs : List (String × Value)) {env : Env} (h : List.lookup ctorKey env = none) :
    curFields ((selfKey, .obj cls fs) :: env) = some fs := by
  unfold curFields
  have hne : (ctorKey == selfKey) = false := by decide
  simp only [List.lookup, hne, h, beq_self_eq_true]

/-! ## attr_reader -/

/-- `attr_reader :x` のメソッド `C#x` の呼び出しは、インスタンス変数 `@x` の値を返し、状態を変えない。 -/
theorem table_reader {ms : Methods} {k : Nat} {cls x : String} {fs : List (String × Value)} {c : Ctx} {st : St}
    (hf : ms.find? (methodKey cls x) = some (ClassMember.toMethod cls (.reader x))) :
    table ms (k + 1) (methodKey cls x) [.obj cls fs] c st = (.ok (Env.lookup fs ("@" ++ x)), st) := by
  refine table_call_pure { st with env := [(selfKey, .obj cls fs)] } hf rfl ?_ rfl
  have hc : curFields [(selfKey, .obj cls fs)] = some fs := curFields_self cls fs rfl
  simp [ClassMember.toMethod, denote, ivar, evalIvar, liftE, hc]

/-- `obj.x`（`attr_reader :x`）は、インスタンス変数 `@x` の値。 -/
theorem dispatch_reader {ms : Methods} {k : Nat} {cls x : String} {fs : List (String × Value)} {c : Ctx} {st : St}
    (hx : (x = "initialize") = False)
    (hf : ms.find? (methodKey cls x) = some (ClassMember.toMethod cls (.reader x))) :
    dispatch (table ms (k + 1)) (.obj cls fs) x [] c st = (.ok (Env.lookup fs ("@" ++ x)), st) := by
  rw [dispatch_obj _ _ _ hx]
  exact table_reader hf

/-! ## C.new -/

/-- `C.new(vs)`: initialize の本体を、ローカル変数 `%ctor` に空のオブジェクトを入れて実行する。本体が出力をせずに終わり、
そのときの `%ctor` が `.obj C fs` なら、`C.new(vs)` は状態を変えずに `.obj C fs` を返す。 -/
theorem newObj_of_body {ms : Methods} {k : Nat} {cls : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st : St} (st2 : St) {v : Value} {fs : List (String × Value)}
    (hf : ms.find? (ctorName cls) = some (ClassMember.toMethod cls (.defn m))) (hinit : m.name = "initialize")
    (hl : m.params.length = vs.length)
    (hb : denote (table ms k) m.body c { st with env := (ctorKey, .obj cls []) :: m.params.zip vs } = (.ok v, st2))
    (hobj : st2.env.lookup ctorKey = .obj cls fs) (hout : st2.out = st.out) :
    newObj (table ms (k + 1)) cls vs c st = (.ok (.obj cls fs), st) := by
  unfold newObj
  refine table_call_pure st2 hf (by simp [ClassMember.toMethod, hinit, hl]) ?_ hout
  simp only [ClassMember.toMethod, hinit, ite_true, List.zip_cons_cons]
  show bindO (denote (table ms k) m.body c _) (fun _ st' => denote (table ms k) (.var ctorKey) c st') = _
  rw [hb]
  simp [denote, var, hobj]

end SpinelSem
