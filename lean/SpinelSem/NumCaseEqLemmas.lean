import SpinelSem.EnumPeekLemmas

/-!
# 数の `===` を開く補題

docs/decisions/2026-12-24-number-case-equality.md。`any?(2)`・`grep(n)`・`in ^n` の仕様を証明するときに使う。

- `int_eqq_run`: `n === w` の結果は `n == w` の結果
- `int_eqq_int`: 数どうしの `n === m` は `n = m` で、状態を変えない
- `int_eqq_ref`: 相手が `==` を持つユーザーのクラスのオブジェクトなら、そのクラスの `==` に n を渡した結果を true か false にしたもの
-/

namespace SpinelSem

theorem builtinEnumTarget_intEqq :
    builtinEnumTarget? "Integer#===" = some (enumMethod "Integer" "===" [cmpA] [] (.opCall .eq .self (.var cmpA)), false) := by
  kernel_rfl

theorem int_eqq_run {ms : Methods} {k : Nat} {n : Int} {w v : Value} {c : Ctx} {st st2 : St} (hms : NoDef ms "Integer#===")
    (h : binopM (table ms k) .eq (.int n) w c { st with env := [(selfKey, .int n), (cmpA, w)] } = (.ok v, st2)) :
    dispatch (table ms (k + 1)) (.int n) "===" [w] c st = (.ok v, { st2 with env := st.env, frames := st.frames }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hb : isBuiltinMethod "Integer" "===" = false := by decide
  have hpr : (Expr.opCall .eq .self (.var cmpA)).hasProcRet = false := by decide
  simp only [selfKey, cmpA] at h
  simp [dispatch, dispatchO, primSendO, runtimeName, Value.className, hb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_intEqq, invokeBuiltinO, invokeDefO, enumMethod]
  simp only [hpr, withHomeO_false]
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, var, Env.lookup, cmpA, h]

/-- 数どうしの `n === m`。 -/
theorem int_eqq_int {ms : Methods} {k : Nat} {n m : Int} {c : Ctx} {st : St} (hms : NoDef ms "Integer#===") :
    dispatch (table ms (k + 1)) (.int n) "===" [.int m] c st = (.ok (.bool (decide (n = m))), st) := by
  rw [int_eqq_run (st2 := { st with env := [(selfKey, .int n), (cmpA, .int m)] }) hms]
  rw [binopM_int _ _ _ _ (by simp)]
  simp [binop, binopO, evalBinOp, intBinOp, liftE]

/-- 相手がユーザーのクラスのオブジェクトなら、`obj == n` を呼び、結果を true か false にする。 -/
theorem int_eqq_ref {ms : Methods} {k a : Nat} {n : Int} {d : String} {v : Value} {c : Ctx} {st st2 : St}
    (hms : NoDef ms "Integer#===") (hd : cmpClassH st.heap d = true)
    (h : table ms k (methodKey d "==") [.ref d a, .int n] c { st with env := [(selfKey, .int n), (cmpA, .ref d a)] } = (.ok v, st2)) :
    dispatch (table ms (k + 1)) (.int n) "===" [.ref d a] c st = (.ok (.bool v.truthy), { st2 with env := st.env, frames := st.frames }) :=
  int_eqq_run hms (by simp [binopM, binopD, hd, boolO, h])

end SpinelSem
