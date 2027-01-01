import SpinelSem.RestLemmas
import SpinelSem.PLemmas

/-! # ユーザーのクラスの inspect と p の補題

`p obj` がユーザーのクラスの値オブジェクト `obj` を表示するとき（docs/decisions/2026-12-19-user-inspect.md）:
内部のメソッド `%inspect` はクラスの `inspect` を呼ぶか、ないときは既定の表示の印を返す（`table_inspect_obj`・
`table_inspect_obj_default`）。`p` はその結果の String を1行書く（`pD_obj_inspect`）か、既定の `#<C:0x… @a=1>` を書く
（`pD_obj_default`）。インスタンス変数の値がオブジェクト・配列などでなければ、その `inspect` は `inspectV?` のとおり（`mapShowO_plain`）。 -/

namespace SpinelSem

/-- `%inspect` の名前は `respond_to?` などの内部の名前と違う。 -/
private theorem inspectKey_ne (c : String) :
    methodKey c "%inspect" ≠ procCallName ∧ methodKey c "%inspect" ≠ methodKey c "respond_to?" ∧
    methodKey c "%inspect" ≠ methodKey c "__send__" ∧ methodKey c "%inspect" ≠ methodKey c "send" ∧
    methodKey c "%inspect" ≠ methodKey c "%splat" ∧ methodKey c "%inspect" ≠ methodKey c digOn ∧
    methodKey c "%inspect" ≠ methodKey c "public_send" := by
  refine ⟨fun h => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg (fun s => s.toList.length) h; simp [methodKey, procCallName] at this
  all_goals simp [methodKey, digOn]

/-- **クラスに `inspect` があれば、`%inspect` はそれを呼ぶ**（値オブジェクト）。 -/
theorem table_inspect_obj {ms : Methods} {k : Nat} {cx : Ctx} {st : St} {c : String} {fs : List (String × Value)}
    {d : MethodDef} (hn : notTaken ms (methodKey c "%inspect") = true) (hk : hashObjKeyOk st.heap c = true)
    (hu : userObjClass st.heap c = true) (hf : ms.find? (methodKey c "inspect") = some d) :
    table ms (k + 1) (methodKey c "%inspect") [.obj c fs] cx st =
      table ms (k + 1) (methodKey c "inspect") [.obj c fs] cx st := by
  simp only [notTaken, Bool.and_eq_true, Option.isNone_iff_eq_none] at hn
  obtain ⟨⟨⟨hs, hb⟩, ha⟩, he⟩ := hn
  obtain ⟨hc, h1, h2, h3, h4, h5, h6⟩ := inspectKey_ne c
  rw [table_succ, table_succ]
  simp [invokeO, hs, hb, ha, hc, he, objIntrospect, Value.className, hk, hu, h1, h2, h3, h4, h5, h6, hf, worldHook?_none_obj]

/-- **クラスに `inspect` がなければ、`%inspect` は既定の表示の印を返す**（値オブジェクト）。`c` は表示する名前のあるクラスで、
`instance_variables_to_inspect` を持たず、書き換えが入れた標準ライブラリのクラスもないとき。 -/
theorem table_inspect_obj_default {ms : Methods} {k : Nat} {cx : Ctx} {st : St} {c : String}
    {fs : List (String × Value)} (hn : notTaken ms (methodKey c "%inspect") = true)
    (hk : hashObjKeyOk st.heap c = true) (hu : userObjClass st.heap c = true)
    (hf : ms.find? (methodKey c "inspect") = none) (hs' : (shownName? c).isSome = true)
    (ho : ms.find? (methodKey c "instance_variables_to_inspect") = none) (hl : ms.any isLibraryMark = false) :
    table ms (k + 1) (methodKey c "%inspect") [.obj c fs] cx st = (.ok inspectDefaultMark, st) := by
  simp only [notTaken, Bool.and_eq_true, Option.isNone_iff_eq_none] at hn
  obtain ⟨⟨⟨hs, hb⟩, ha⟩, he⟩ := hn
  obtain ⟨hc, h1, h2, h3, h4, h5, h6⟩ := inspectKey_ne c
  rw [table_succ]
  simp [invokeO, hs, hb, ha, hc, he, objIntrospect, Value.className, hk, hu, h1, h2, h3, h4, h5, h6, hf, ho, worldHook?_none_obj,
    show shownName? c ≠ none from fun h => by simp [h] at hs', fromLibrary, hl]

/-- オブジェクト・配列などでない値（`showO` が `inspectV?` に任せる値）。 -/
def Value.plainShow : Value → Bool
  | .ref _ _ | .obj _ _ => false
  | _ => true

/-- オブジェクト・配列などでない値の `showO` は `inspectV?`。 -/
theorem showO_plain {inv : String → List Value → St → Outcome Value} {n : Nat} {stk : List Nat} {v : Value} {st : St}
    {t : String} (hv : v.plainShow = true) (ht : inspectV? st.heap (st.heap.length + 1) stk v = some t) :
    showO inv (n + 1) stk v st = (.ok t, st) := by
  cases v <;> simp_all [Value.plainShow, showO]

/-- オブジェクト・配列などでない値の並びの `showO` は、それぞれの `inspectV?`。状態は変えない。 -/
theorem mapShowO_plain {inv : String → List Value → St → Outcome Value} {n : Nat} {stk : List Nat} {st : St}
    {keep : Heap → Bool} (hk : keep st.heap = true) (f : Value → String) :
    ∀ (xs : List Value), (∀ x ∈ xs, x.plainShow = true ∧ inspectV? st.heap (st.heap.length + 1) stk x = some (f x)) →
      mapShowO keep (showO inv (n + 1) stk) xs st = (.ok (xs.map f), st)
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x (by simp)
    have ih := mapShowO_plain (inv := inv) (n := n) (stk := stk) (st := st) hk f xs (fun y hy => h y (by simp [hy]))
    simp [mapShowO, showO_plain hx.1 hx.2, bindO, hk, ih]

/-- **`p obj`（クラスの `inspect` が ASCII の String を返す）**: その String を1行書き、`obj` を返す。 -/
theorem pD_obj_inspect {inv : String → List Value → St → Outcome Value} {c : String} {fs : List (String × Value)}
    {st st1 : St} {s : String} (hu : userObjClass st.heap c = true) (hi : inspectTop? st.heap (.obj c fs) = none)
    (hinv : inv (methodKey c "%inspect") [.obj c fs] st = (.ok (.str s), st1)) (hs : isAscii s = true) :
    pD inv [.obj c fs] st = (.ok (.obj c fs), { st1 with out := (s ++ "\n") :: st1.out }) := by
  obtain ⟨N, hN⟩ : ∃ N, st.heap.length + showDepth = N + 1 := ⟨st.heap.length + showDepth - 1, by simp [showDepth]⟩
  have hm0 : [Value.obj c fs].mapM (inspectTop? st.heap) = none := by simp [hi]
  rw [pD, hm0]
  simp only [pLinesO, hN]
  rw [showO]
  simp only [hu, ite_true, hinv, bindO, inspectMark?, inspectResult?, hs, pResultO]

/-- **`p obj`（クラスに `inspect` がない）**: インスタンス変数の値がオブジェクト・配列などでなければ、既定の
`#<C:0x0000000000000000 @a=1, @b=2>`（値は `inspectV?`）を1行書き、`obj` を返す。 -/
theorem pD_obj_default {inv : String → List Value → St → Outcome Value} {c : String} {fs : List (String × Value)}
    {st st1 : St} (f : Value → String) (hu : userObjClass st.heap c = true)
    (hi : inspectTop? st.heap (.obj c fs) = none)
    (hinv : inv (methodKey c "%inspect") [.obj c fs] st = (.ok inspectDefaultMark, st1))
    (hf : ∀ p ∈ ivarsShown fs, p.2.plainShow = true ∧ inspectV? st1.heap (st1.heap.length + 1) [] p.2 = some (f p.2)) :
    pD inv [.obj c fs] st =
      (.ok (.obj c fs), { st1 with
        out := (objInspectShown c (ivarsShown fs) ((ivarsShown fs).map (fun p => f p.2)) ++ "\n") :: st1.out }) := by
  obtain ⟨N, hN⟩ : ∃ N, st.heap.length + showDepth = N + 1 + 1 :=
    ⟨st.heap.length + showDepth - 2, by simp [showDepth]⟩
  have hm := mapShowO_plain (inv := inv) (n := N) (stk := []) (st := st1) (keep := fun _ => true) rfl f
    ((ivarsShown fs).map (·.2)) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact hf p hp)
  have hm0 : [Value.obj c fs].mapM (inspectTop? st.heap) = none := by simp [hi]
  rw [pD, hm0]
  simp only [pLinesO, hN]
  rw [showO]
  simp only [hu, ite_true, hinv, bindO, inspectMark?, inspectDefaultMark, List.lookup, ivarsOnly, hm, pResultO, List.map_map]
  rfl

end SpinelSem
