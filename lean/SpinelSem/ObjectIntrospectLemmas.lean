import SpinelSem.HashMoreLemmas
import SpinelSem.ClassWorldLemmas

/-!
# ユーザーのクラスのオブジェクトの respond_to?・__send__・defined?(@x)・Hash のキー

docs/decisions/2026-12-16-object-introspect.md。Spinel の packages/observer（Observable）が使う Object のメソッドと、
オブジェクトをキーにする Hash。

- `respond_to_defined`・`respond_to_undefined`: `respond_to?(m)` はメソッド表に `C#m` があれば true、なく Object も持たない名前なら false
- `send_target`・`invokeO_send`: `v.__send__(:m, ...)` は `v.m(...)` と同じメソッドを同じ引数で呼ぶ
- `ivar_defined_heap`: `defined?(@x)` は、ヒープのオブジェクトのインスタンス変数の表に `@x` があれば `"instance-variable"`、なければ nil
- `hashObjKey_set`・`hashObjKey_get`・`hashObjKey_key`・`hashLookup_insert_ref`: ヒープのオブジェクトのキーは同一性（クラスと番地）で
  比べる。`[]=` で入れたオブジェクトで引くと入れた値、別のオブジェクトで引くと元のまま
- `inclToMethods_heap`: インスタンス変数に代入するモジュールを include したクラスはヒープに置く
-/

namespace SpinelSem

variable {ms : Methods} {st : St} {c h : String} {a : Nat}

theorem respond_to_defined {d : MethodDef} (hk : hashObjKeyOk st.heap c = true) (hp : '%' ∉ h.toList)
    (hi : h ≠ "initialize") (hf : ms.find? (methodKey c h) = some d) :
    objIntrospect ms (methodKey c "respond_to?") [.ref c a, .sym h] st = some (.inl (.ok (.bool true), st)) := by
  have hd : methodKey c "respond_to?" ≠ methodKey c digOn := by simp [methodKey, digOn]
  simp [objIntrospect, Value.className, hk, hp, hi, hf, hd]

theorem respond_to_undefined (hk : hashObjKeyOk st.heap c = true) (hp : '%' ∉ h.toList)
    (hi : h ≠ "initialize") (hf : ms.find? (methodKey c h) = none) (hn : isMethodName h = true)
    (ht : h ∉ topReservedNames) (hc : "Comparable" ∉ includedH st.heap c) (he : "Enumerable" ∉ includedH st.heap c) :
    objIntrospect ms (methodKey c "respond_to?") [.ref c a, .sym h] st = some (.inl (.ok (.bool false), st)) := by
  have hd : methodKey c "respond_to?" ≠ methodKey c digOn := by simp [methodKey, digOn]
  simp [objIntrospect, Value.className, hk, hp, hi, hf, hn, ht, hc, he, hd]

theorem send_target {d : MethodDef} {rest : List Value} (hk : hashObjKeyOk st.heap c = true) (hp : '%' ∉ h.toList)
    (hi : h ≠ "initialize") (hf : ms.find? (methodKey c h) = some d) :
    objIntrospect ms (methodKey c "__send__") (.ref c a :: .sym h :: rest) st = some (.inr (d, .ref c a :: rest)) := by
  have h1 : methodKey c "__send__" ≠ methodKey c "respond_to?" := by simp [methodKey]
  have hd : methodKey c "__send__" ≠ methodKey c digOn := by simp [methodKey, digOn]
  simp [objIntrospect, Value.className, sendNameArgs, hk, hp, hi, hf, h1, hd]

/-- `v.__send__(:m, ...)` は `v.m(...)` と同じ: クラスが `__send__` を表に持たない（`reservedMethodNames` が定義させない）とき、
`C#__send__` の呼び出しは `C#m` の呼び出しと同じ結果になる。 -/
theorem invokeO_send {mode : IntMode} {run : MethodDef → St → Outcome Value} {d : MethodDef} {rest : List Value}
    (hk : hashObjKeyOk st.heap c = true) (hp : '%' ∉ h.toList) (hi : h ≠ "initialize")
    (hf : ms.find? (methodKey c h) = some d) (hs : ms.find? (methodKey c "__send__") = none)
    (hb : blockTarget? ms (methodKey c "__send__") = none) (ha : procArgTarget? ms (methodKey c "__send__") = none)
    (hc : methodKey c "__send__" ≠ procCallName) (he : builtinEnumTarget? (methodKey c "__send__") = none) :
    invokeO mode ms run (methodKey c "__send__") (.ref c a :: .sym h :: rest) st =
      invokeO mode ms run (methodKey c h) (.ref c a :: rest) st := by
  simp only [invokeO, hs, hb, ha, hc, ↓reduceIte, he, worldHook?_none_of_def hf, send_target hk hp hi hf, hf]

theorem ivar_defined_heap {x : String} {fs : List (String × Value)} (hk : hashObjKeyOk st.heap c = true)
    (hfs : fieldsGet st.heap a = some fs) :
    objIntrospect ms (methodKey c "%ivar_defined") [.ref c a, .str x] st =
      some (.inl (.ok (if fs.any (fun p => p.1 == x) then .str "instance-variable" else .nil), st)) := by
  have h1 : methodKey c "%ivar_defined" ≠ methodKey c "respond_to?" := by simp [methodKey]
  have h2 : methodKey c "%ivar_defined" ≠ methodKey c "__send__" := by simp [methodKey]
  have h3 : methodKey c "%ivar_defined" ≠ methodKey c "send" := by simp [methodKey]
  have h4 : methodKey c "%ivar_defined" ≠ methodKey c "%splat" := by simp [methodKey]
  have hd : methodKey c "%ivar_defined" ≠ methodKey c digOn := by simp [methodKey, digOn]
  have h5 : methodKey c "%ivar_defined" ≠ methodKey c "%inspect" := by simp [methodKey]
  have h6 : methodKey c "%ivar_defined" ≠ methodKey c "public_send" := by simp [methodKey]
  simp [objIntrospect, Value.className, hk, hfs, h1, h2, h3, h4, h5, h6, hd]

/-! ## オブジェクトのキー -/

variable {es : List (Value × Value)} {dflt : Value} {b b' : Nat}

theorem hashObjKey_set {v : Value} (hg : hashGet st.heap a = some (es, dflt, 0)) :
    hashObjKeyO a (.ref c b) "[]=" [v] st = (.ok v, st.setHeap a (.hash (hashInsert es (.ref c b) v) dflt 0)) := by
  simp [hashObjKeyO, hg]

theorem hashObjKey_get (hg : hashGet st.heap a = some (es, dflt, n)) :
    hashObjKeyO a (.ref c b) "[]" [] st = (.ok ((hashLookup es (.ref c b)).getD dflt), st) := by
  simp [hashObjKeyO, hg]

theorem hashObjKey_key (hg : hashGet st.heap a = some (es, dflt, n)) :
    hashObjKeyO a (.ref c b) "key?" [] st = (.ok (.bool (hashLookup es (.ref c b)).isSome), st) := by
  simp [hashObjKeyO, hg]

/-- オブジェクトのキーで `[]=` してから同じオブジェクトで引くと入れた値、別のオブジェクト（番地かクラスが違う）で引くと元のまま。 -/
theorem hashLookup_insert_ref {v : Value} {c' : String} :
    hashLookup (hashInsert es (.ref c b) v) (.ref c' b') =
      if c' = c ∧ b' = b then some v else hashLookup es (.ref c' b') := by
  rw [hashLookup_hashInsert]
  simp [keyNorm]

/-! ## インスタンス変数に代入するモジュール -/

/-- 継承しない・Struct でないクラスに、インスタンス変数に代入するモジュールを include すると、どのメソッドも `allocFirst`
を通す（initialize の先頭でオブジェクトをヒープに移す）。 -/
theorem inclToMethods_heap {cd : ClassDef} (hm : cd.inclMutates ms = true) :
    cd.inclToMethods ms = (cd.members.reverse.map (ClassMember.toMethod cd.name) ++ cd.inclMethods ms ++
      (if cd.members.any ClassMember.isInit then [] else [({ name := ctorName cd.name, params := [ctorKey], body := .var ctorKey } : MethodDef)])).map
      (MethodDef.allocFirst cd.name) := by
  simp [ClassDef.inclToMethods, hm]

end SpinelSem
