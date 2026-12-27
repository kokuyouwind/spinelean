import SpinelSem.HeapLemmas

/-!
# Proc の仕様の証明の補題

- とらえられる変数（`cvar` / `cassign`）の読み書き（`cvar_run`・`cassign_cell`・`cassign_plain`）
- Proc の呼び出し `p.call(vs)` は、メソッド表の呼び出し先を名前 `procCallName` で呼ぶ（`dispatch_proc`）。
  呼び出し先は、Proc の環境に引数を束縛して本体を実行する（`table_proc_call`）
- `&blk` を受け取るメソッドに Proc を渡す呼び出し（`table_procArg_call`）
- Proc の `call` に渡したブロックは使われない（`blockDispatchO_proc_call`）。`Hash#to_proc` の Proc（`dispatch_hash_to_proc`）

docs/decisions/2026-11-30-proc.md
-/

namespace SpinelSem

section Run
variable {c : Ctx} {st : St}

theorem cvar_run (x : String) : cvar x c st = (.ok (cellRead st.heap (st.env.lookup x)), st) := rfl

/-- セルの中身を読む。 -/
theorem cellRead_cell {h : Heap} {a : Nat} {v : Value} (ha : h[a]? = some (.cell v)) : cellRead h (.ref "%cell" a) = v := by
  simp [cellRead, ha]

/-- 変数がセルなら、代入はセルの中身を書き換える（ローカル変数は変わらない）。 -/
theorem cassign_cell {x : String} {a : Nat} (hx : st.env.lookup x = .ref "%cell" a) (v : Value) :
    cassign x v c st = (.ok v, st.setHeap a (.cell v)) := by
  simp [cassign, cassignO, hx]

/-- 変数がセルでなければ、ふつうの代入。 -/
theorem cassign_plain {x : String} (hx : ∀ a, st.env.lookup x ≠ .ref "%cell" a) (v : Value) :
    cassign x v c st = (.ok v, { st with env := st.env.set x v }) := by
  unfold cassign cassignO
  split
  · rename_i a h; exact absurd h (hx a)
  · rfl

/-- Proc の `call` は、呼び出し先を名前 `procCallName` で、Proc を先頭の引数にして呼ぶ。 -/
theorem dispatch_proc (call : Callee) (p : Nat) (vs : List Value) :
    dispatch call (.ref "Proc" p) "call" vs c st = call procCallName (.ref "Proc" p :: vs) c st := by
  simp [dispatch, dispatchO, procSendO, procCallAlias]

/-- Proc の `[]`・`===`・`yield` は `call` と同じ（docs/decisions/2026-12-13-proc-compose-curry.md）。 -/
theorem dispatch_proc_alias (call : Callee) (p : Nat) (f : String) (vs : List Value)
    (hf : f = "[]" ∨ f = "===" ∨ f = "yield") :
    dispatch call (.ref "Proc" p) f vs c st = call procCallName (.ref "Proc" p :: vs) c st := by
  rcases hf with rfl | rfl | rfl <;> simp [dispatch, dispatchO, procSendO, procCallAlias]

/-- Proc の `call`・`[]`・`===`・`yield` にブロックを渡しても、ブロックは使われず、ブロックなしの呼び出しと同じ
（docs/decisions/2026-12-14-proc-block-hash-to-proc.md）。`hn` は、ブロックを呼び先に渡す `:m.to_proc` などの Proc でないこと。 -/
theorem blockDispatchO_proc_call {mode : IntMode} {inv : String → List Value → St → Outcome Value} {b : Blk}
    {bound : Nat} (p : Nat) (f : String) (vs : List Value) (st : St) (hf : procCallAlias f = true)
    (hn : procHandsBlock st.heap 8 (.ref "Proc" p) = false) :
    blockDispatchO mode inv b bound (.ref "Proc" p) f vs st = inv procCallName (.ref "Proc" p :: vs) st := by
  simp [blockDispatchO, hf, hn]

/-- `h.to_proc` は、引数 `%k` の lambda で本体が `%h[%k]` の Proc を新しい番地に置く
（docs/decisions/2026-12-14-proc-block-hash-to-proc.md）。 -/
theorem dispatch_hash_to_proc (call : Callee) (a : Nat) (es : List (Value × Value)) (d : Value) (n : Nat)
    (ha : hashGet st.heap a = some (es, d, n)) :
    dispatch call (.ref "Hash" a) "to_proc" [] c st = allocO "Proc" (hashProcObj a) st := by
  simp [dispatch, dispatchO, enumFallback, builtinEnumPlainNames, ownKeyArg, hashSendO, hashSendCore, ha]

end Run

/-- **Proc の呼び出し**: メソッド表の呼び出し先で Proc を呼ぶと、Proc の環境に引数を束縛して本体を実行し、
ローカル変数と `frames` を元に戻す（proc の場合。`next` で終わっても同じ）。 -/
theorem table_proc_call {ms : Methods} {k : Nat} {p : Nat} {ps : List String} {body : Expr} {env : Env}
    {ws : List Value} {c : Ctx} {st st2 : St} {v : Value}
    (hf : ms.find? procCallName = none) (hbt : blockTarget? ms procCallName = none)
    (hpt : procArgTarget? ms procCallName = none)
    (hh : st.heap[p]? = some (.proc false ps body env))
    (hb : denote (table ms k) body c { st with env := bindParams env ps (yieldArgs ps ws st.heap) } = (.ok v, st2))
    (hp : body.hasProcRet = false := by no_proc_ret)
    (hr : procRest? ps = none := by no_proc_rest) :
    table ms (k + 1) procCallName (.ref "Proc" p :: ws) c st = (.ok v, { st2 with env := st.env, frames := st.frames }) := by
  rw [table_succ]
  simp [invokeO, hf, hbt, hpt, invokeProcO, procCallO, hr, procApplyO, hh, hb, hp]

/-- lambda の呼び出し（引数の数が合うとき）。 -/
theorem table_lambda_call {ms : Methods} {k : Nat} {p : Nat} {ps : List String} {body : Expr} {env : Env}
    {ws : List Value} {c : Ctx} {st st2 : St} {v : Value}
    (hf : ms.find? procCallName = none) (hbt : blockTarget? ms procCallName = none)
    (hpt : procArgTarget? ms procCallName = none)
    (hh : st.heap[p]? = some (.proc true ps body env)) (hl : ps.length = ws.length)
    (hb : denote (table ms k) body c { st with env := bindParams env ps ws } = (.ok v, st2))
    (hp : body.hasProcRet = false := by no_proc_ret)
    (hr : procRest? ps = none := by no_proc_rest) :
    table ms (k + 1) procCallName (.ref "Proc" p :: ws) c st = (.ok v, { st2 with env := st.env, frames := st.frames }) := by
  rw [table_succ]
  simp [invokeO, hf, hbt, hpt, invokeProcO, procCallO, hr, procApplyO, hh, hb, hl, hp]

/-- **`&blk` を受け取るメソッドの呼び出し**: Proc（か nil）`pv` を `&blk` の引数に入れて本体を実行する。 -/
theorem table_procArg_call {ms : Methods} {k : Nat} {g b : String} {m : MethodDef} {pv : Value} {ws : List Value}
    {c : Ctx} {st st2 : St} {v : Value}
    (hf : ms.find? (procArgName g) = none) (hbt : blockTarget? ms (procArgName g) = none)
    (hpt : procArgTarget? ms (procArgName g) = some g) (hg : ms.find? g = some m) (hbp : m.blockParam = some b)
    (hok : procArgOk pv = true) (hl : m.params.length = ws.length)
    (hb : denote (table ms k) m.body c { st with env := (b, pv) :: m.params.zip ws } = (.ok v, st2))
    (hp : m.body.hasProcRet = false := by no_proc_ret) (hrest : m.rest = none := by no_rest) :
    table ms (k + 1) (procArgName g) (pv :: ws) c st = (.ok v, { st2 with env := st.env, frames := st.frames }) := by
  rw [table_succ]
  simp [invokeO, hf, hbt, hpt, invokeProcArgO_of_ok hok, invokeProcArgRefO, hg, hbp, hok, hl, hb, hp, hrest]

end SpinelSem
