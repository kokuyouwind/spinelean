import SpinelSem.HeapLemmas

/-!
# 添字を読むだけのメソッドの呼び出し

docs/decisions/2026-12-24-boundary-ints.md。本体が `xs[i]`・`s[i]` のメソッドは、添字が `long` に収まらなければ RangeError で終わり、
収まれば値を返す。`table_call_index` は、この2つをまとめて1つの式（`arrIndexE`・`strIndexE`）で言う。

- `arrIndexE_error`・`strIndexE_error`: 添字を読むときに起きる失敗は `longArgErr` だけ
- `table_call_index`: 本体の結果が、値か `longArgErr` のメソッドの呼び出し
-/

namespace SpinelSem

theorem arrIndexE_error {xs : List Value} {i : Int} {e : Error} (h : arrIndexE xs i = .error e) : e = longArgErr := by
  unfold arrIndexE at h
  split at h <;> cases h
  rfl

theorem strIndexE_error {s : String} {i : Int} {e : Error} (h : strIndexE s i = .error e) : e = longArgErr := by
  unfold strIndexE at h
  split at h <;> cases h
  rfl

/-- 本体の結果 `r` が、値か `longArgErr` のメソッドの呼び出し。 -/
theorem table_call_index {ms : Methods} {k : Nat} {f : String} {m : MethodDef} {vs : List Value} {c : Ctx} {st st2 : St}
    {r : Except Error Value} (hf : ms.find? f = some m) (hl : m.params.length = vs.length)
    (hb : denote (table ms k) m.body c { st with env := m.params.zip vs } = (r, st2)) (hr : ∀ e, r = .error e → e = longArgErr)
    (hp : m.body.hasProcRet = false := by no_proc_ret) (hrest : m.rest = none := by no_rest) :
    table ms (k + 1) f vs c st = (r, { st2 with env := st.env, frames := st.frames }) := by
  cases r with
  | ok v => exact table_call hf hl hb hp hrest
  | error e =>
    obtain rfl := hr e rfl
    exact table_call_error hf hl hb (by intro _ h; cases h) hp hrest

end SpinelSem
