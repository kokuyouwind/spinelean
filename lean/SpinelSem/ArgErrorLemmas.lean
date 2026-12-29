import SpinelSem.Eval

/-!
# 引数の数と型が合わない呼び出しの例外の補題（docs/decisions/2026-12-25-argument-errors.md）

引数の表（`ArgErrorData.lean`）を引いた答えは、いつも Ruby の例外（`Error.exc`）か none で、fuel 切れや `break` にはならない。
-/

namespace SpinelSem

theorem argTypeErr?_exc {vs : List Value} : ∀ {steps : List (Nat × Nat)} {e : Error}, argTypeErr? vs steps = some e →
    ∃ c m, e = .exc c m
  | [], _, h => by simp [argTypeErr?] at h
  | (i, k) :: rest, e, h => by
    unfold argTypeErr? at h
    repeat' split at h
    all_goals first
      | cases h; done
      | exact argTypeErr?_exc h
      | (simp only [Option.map_eq_some_iff] at h
         obtain ⟨s, _, rfl⟩ := h
         exact ⟨_, _, rfl⟩)

theorem argCountErr?_exc {c f : String} {n : Nat} {e : Error} (h : argCountErr? c f n = some e) : ∃ c m, e = .exc c m := by
  unfold argCountErr? at h
  split at h
  · split at h <;> cases h
    exact ⟨_, _, rfl⟩
  · cases h

theorem argErr?_exc {c f : String} {vs : List Value} {e : Error} (h : argErr? c f vs = some e) : ∃ c m, e = .exc c m := by
  unfold argErr? at h
  split at h
  · rename_i hc; cases h; exact argCountErr?_exc hc
  · repeat' split at h
    all_goals first | cases h; done | exact argTypeErr?_exc h

/-- `argErr?` で決まらなければ `d` の例外: Ruby の例外か、`d` そのもの。 -/
theorem argErr?_getD (c f : String) (vs : List Value) (d : Error) :
    (∃ c' m, (argErr? c f vs).getD d = .exc c' m) ∨ (argErr? c f vs).getD d = d := by
  cases h : argErr? c f vs with
  | none => exact .inr rfl
  | some e => obtain ⟨c', m, rfl⟩ := argErr?_exc h; exact .inl ⟨c', m, rfl⟩

/-- `argMiss` は、Ruby の例外か、意味論の対象外。 -/
theorem argMiss_cases (c f : String) (vs : List Value) (why : String) :
    (∃ c' m, argMiss c f vs why = .exc c' m) ∨ argMiss c f vs why = .outOfModel why :=
  argErr?_getD c f vs _

end SpinelSem
