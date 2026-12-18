import SpinelSem.RubyMLemmas

namespace SpinelSem

/-!
# Bignum（int64 の外の整数）を含む演算の補題

被演算子に int64 の外の値がある Integer の演算は、Spinel モードでも int64 の検査をせず値を返す
（`IntMode.checkArgs`。docs/decisions/2026-12-18-bignum.md）。ここでは、結果の範囲によらずに値が決まる形の補題を置く。

- `checkArgs_of_big`: 被演算子のどれかが int64 の外なら、どのモードでも値
- `checkArgs_ok`: 結果が収まる（`Fits`）か、被演算子のどれかが int64 の外なら値
- `evalBinOp_*_big`: `+ - * / %` で、どちらかの被演算子が int64 の外の形
-/

theorem checkArgs_of_big {m : IntMode} {op : String} {args : List Int} {n : Int} (h : args.all inInt64 = false) :
    m.checkArgs op args n = .ok (.int n) := by
  cases m
  · rfl
  · show (if args.all inInt64 = true then _ else _) = _
    simp [h]

theorem checkArgs_ok {m : IntMode} {op : String} {args : List Int} {n : Int}
    (h : Fits m n ∨ args.all inInt64 = false) : m.checkArgs op args n = .ok (.int n) := by
  rcases h with h | h
  · exact checkArgs_of_fits h op args
  · exact checkArgs_of_big h

theorem all_inInt64_pair {a b : Int} (h : inInt64 a = false ∨ inInt64 b = false) : [a, b].all inInt64 = false := by
  rcases h with h | h <;> simp [h]

theorem evalBinOp_add_big {m : IntMode} {a b : Int} (h : inInt64 a = false ∨ inInt64 b = false) :
    evalBinOp m .add (.int a) (.int b) = .ok (.int (a + b)) := checkArgs_of_big (all_inInt64_pair h)
theorem evalBinOp_sub_big {m : IntMode} {a b : Int} (h : inInt64 a = false ∨ inInt64 b = false) :
    evalBinOp m .sub (.int a) (.int b) = .ok (.int (a - b)) := checkArgs_of_big (all_inInt64_pair h)
theorem evalBinOp_mul_big {m : IntMode} {a b : Int} (h : inInt64 a = false ∨ inInt64 b = false) :
    evalBinOp m .mul (.int a) (.int b) = .ok (.int (a * b)) := checkArgs_of_big (all_inInt64_pair h)
theorem evalBinOp_div_big {m : IntMode} {a b : Int} (hb : b ≠ 0) (h : inInt64 a = false ∨ inInt64 b = false) :
    evalBinOp m .div (.int a) (.int b) = .ok (.int (a.fdiv b)) := by
  simp [evalBinOp, intBinOp, hb, checkArgs_of_big (all_inInt64_pair h)]
theorem evalBinOp_mod_big {m : IntMode} {a b : Int} (hb : b ≠ 0) (h : inInt64 a = false ∨ inInt64 b = false) :
    evalBinOp m .mod (.int a) (.int b) = .ok (.int (a.fmod b)) := by
  simp [evalBinOp, intBinOp, hb, checkArgs_of_big (all_inInt64_pair h)]

/-- `+` の結果が収まるか、被演算子のどちらかが int64 の外なら値。 -/
theorem evalBinOp_add_ok {m : IntMode} {a b : Int} (h : Fits m (a + b) ∨ inInt64 a = false ∨ inInt64 b = false) :
    evalBinOp m .add (.int a) (.int b) = .ok (.int (a + b)) := by
  rcases h with h | h
  · exact evalBinOp_add h
  · exact evalBinOp_add_big h

theorem inInt64_iff (n : Int) : inInt64 n = true ↔ (-9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807) := by
  simp only [inInt64, int64Min, int64Max, Bool.and_eq_true]
  exact ⟨fun h => ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩, fun h => ⟨decide_eq_true h.1, decide_eq_true h.2⟩⟩

theorem inInt64_false_iff (n : Int) : inInt64 n = false ↔ (n < -9223372036854775808 ∨ 9223372036854775807 < n) := by
  have := inInt64_iff n
  cases h : inInt64 n <;> simp_all <;> omega

theorem fits_of_inInt64 {m : IntMode} {n : Int} (h : inInt64 n = true) : Fits m n := by
  rw [inInt64_iff] at h
  exact .inr ⟨by simp [int64Min]; omega, by simp [int64Max]; omega⟩

end SpinelSem
