import SpinelSem.Eval

/-!
# クラスの表を持つ意味論（試作）の補題

`invokeO` は、クラスの仕組みの前に `worldHook?` を見る（docs/decisions/2027-01-01-class-world.md）。表を持たないこれまでの読み方の
プログラムでは、`worldHook?` は何もしない（`none`）ことを示す。これまでの補題の証明は、これで `worldHook?` の分岐を消す。
-/

namespace SpinelSem

/-- 名前が `%world`・`%world&proc`・`%w:...` のどれでもなければ、`worldHook?` は何もしない。 -/
theorem worldHook?_none {ms : Methods} {f : String} {vs : List Value} {st : St} (h1 : f ≠ "%world") (h2 : f ≠ "%world&proc")
    (h3 : worldName f = false) : worldHook? ms f vs st = none := by
  simp [worldHook?, h1, h2, h3]

theorem worldName_methodKey (c g h : String) : worldName (methodKey c g) = worldName (methodKey c h) := by
  simp only [worldName, methodKey, String.toList_append]
  rcases c.toList with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
  · simp
  · simp
  · simp
  · simp only [List.cons_append]
    split <;> split <;> simp_all

theorem methodKey_ne {c g f : String} (h : '#' ∉ f.toList) : methodKey c g ≠ f := by
  intro e; subst e; simp [methodKey] at h

/-- クラス `c` のメソッドがメソッドの表にあれば、`c` の名前の呼び出しで `worldHook?` は何もしない。 -/
theorem worldHook?_none_of_def {ms : Methods} {c g h : String} {d : MethodDef} {vs : List Value} {st : St}
    (hf : ms.find? (methodKey c h) = some d) : worldHook? ms (methodKey c g) vs st = none := by
  simp only [worldHook?, ite_eq_right (methodKey_ne (c := c) (g := g) (f := "%world") (by decide)),
    ite_eq_right (methodKey_ne (c := c) (g := g) (f := "%world&proc") (by decide))]
  rw [ite_eq_right]
  intro hw
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hw
  have hd := List.find?_some hf
  have hm := List.mem_of_find?_eq_some hf
  simp only [beq_iff_eq] at hd
  exact hw.1.2 d hm (by rw [hd, worldName_methodKey c h g]; exact hw.1.1)

theorem worldHook?_none_of_skips {ms : Methods} {c g : String} {vs : List Value} {st : St}
    (hs : worldSkips (methodKey c g) vs = true) : worldHook? ms (methodKey c g) vs st = none := by
  simp [worldHook?, methodKey_ne (c := c) (g := g) (f := "%world") (by decide),
    methodKey_ne (c := c) (g := g) (f := "%world&proc") (by decide), hs]

/-- `%ivar_defined` の呼び出しで、`worldHook?` は何もしない。 -/
theorem worldHook?_none_ivar {ms : Methods} {c : String} {vs : List Value} {st : St} :
    worldHook? ms (methodKey c "%ivar_defined") vs st = none := by
  refine worldHook?_none_of_skips ?_
  have h : (methodKey c "%ivar_defined").toList = c.toList ++ "#%ivar_defined".toList := by
    simp [methodKey]
  simp [worldSkips, h]

/-- 値オブジェクトのメソッドの呼び出しで、`worldHook?` は何もしない。 -/
theorem worldHook?_none_obj {ms : Methods} {c d g : String} {fs : List (String × Value)} {vs : List Value} {st : St} :
    worldHook? ms (methodKey c g) (.obj d fs :: vs) st = none :=
  worldHook?_none_of_skips (by simp [worldSkips])

end SpinelSem
