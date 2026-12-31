import SpinelSem.SpecSupport
import SpinelSem.ClassWorldLemmas

/-!
# 値にしたクラスやモジュールの関数の呼び出し

`k = C; k.f(x)` は、メソッド表に `Class#f` がなければ、`C.f(x)` と同じに動く（docs/decisions/2026-12-25-module-values.md）。
具体的なメソッド表と名前なら、前提はどれも `with_unfolding_all rfl` で示せる。
-/

namespace SpinelSem

/-- `Class#f` の答えになるメソッド表の関数。f は、意味論が特別に扱う名前のどれでもない。 -/
theorem objIntrospect_class {ms : Methods} {C f : String} {m : MethodDef} {args : List Value} {st : St}
    (hf : ms.find? (C ++ "." ++ f) = some m) (hw : hashObjKeyOk st.heap "Class" = true)
    (hs : [digOn, "respond_to?", "__send__", "send", "%splat", "%inspect", "%ivar_defined",
      "public_send"].all (fun g => methodKey "Class" f ≠ methodKey "Class" g) = true)
    (hn : String.ofList ((methodKey "Class" f).toList.drop 6) = f) :
    objIntrospect ms (methodKey "Class" f) (classVal C :: args) st = some (.inr (m, args)) := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
  have hc : (classVal C).className = "Class" := rfl
  have hv : classValOf? (classVal C) = some C := rfl
  unfold objIntrospect
  simp only [hc, ite_eq_right h1]
  simp only [classVal] at hv ⊢
  simp [hw, h2, h3, h4, h5, h6, h7, h8, hv, hn, hf]

/-- 変数に入れたクラス `C` の `k.f(args)` は、クラスの関数 `C.f(args)` の呼び出しになる。 -/
theorem class_function_call {ms : Methods} {C f : String} {m : MethodDef} {args : List Value} {k : Nat} {c : Ctx} {st : St}
    (hf : ms.find? (C ++ "." ++ f) = some m) (hk : ms.find? (methodKey "Class" f) = none)
    (hb : blockTarget? ms (methodKey "Class" f) = none) (hp : procArgTarget? ms (methodKey "Class" f) = none)
    (hc : methodKey "Class" f ≠ procCallName) (he : builtinEnumTarget? (methodKey "Class" f) = none)
    (hw : hashObjKeyOk st.heap "Class" = true)
    (hs : [digOn, "respond_to?", "__send__", "send", "%splat", "%inspect", "%ivar_defined",
      "public_send"].all (fun g => methodKey "Class" f ≠ methodKey "Class" g) = true)
    (hn : String.ofList ((methodKey "Class" f).toList.drop 6) = f)
    (ha : f ≠ allocName) (hi : f ≠ "initialize") :
    dispatch (table ms (k + 1)) (classVal C) f args c st = table ms (k + 1) (C ++ "." ++ f) args c st := by
  have h : dispatch (table ms (k + 1)) (classVal C) f args c st = table ms (k + 1) (methodKey "Class" f) (classVal C :: args) c st := by
    show dispatchO c.mode _ (classVal C) f args st = _
    simp [dispatchO, classVal, ha, hi]
  have hq : worldHook? ms (methodKey "Class" f) (classVal C :: args) st = none :=
    worldHook?_none (methodKey_ne (by decide)) (methodKey_ne (by decide)) (by rw [worldName_methodKey "Class" f ""]; decide)
  rw [h, table_succ, table_succ]
  simp only [invokeO, hf, hk, hb, hp, he, hq, objIntrospect_class hf hw hs hn, ite_eq_right hc]

end SpinelSem
