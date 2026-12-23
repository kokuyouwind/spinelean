import SpinelSem.StringLemmas

/-!
# Math の双曲線関数・cbrt・log10・log1p・expm1・erf・erfc・gamma・lgamma の補題

docs/decisions/2026-12-22-math-libm-rest.md。値を決める `settle` が返す値の意味、特別な値、定義域の外、`Math.gamma` と階乗。
-/

namespace SpinelSem

open Float.Model.UnpackedFloat (Sign)

/-- `settle` が値を返すのは、真の値を正しく丸めた値があって、glibc が返しうる値がどれもそれとビット単位で等しいときだけ。 -/
theorem libm_settle_val {xs : List Float.Model} {enc : MathReal.Enc} {r : Float.Model} (h : Libm.settle xs enc = .val r) :
    MathReal.nearest enc = some r ∧ xs ≠ [] ∧ ∀ a ∈ xs, a.toBits = r.toBits := by
  cases xs with
  | nil => simp [Libm.settle] at h
  | cons a as =>
    simp only [Libm.settle] at h
    split at h
    · rename_i hall
      split at h
      · rename_i r' hr
        split at h
        · rename_i heq
          cases h
          have ha : r.toBits = a.toBits := by simpa using heq
          refine ⟨hr, by simp, fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ha.symm
          · have := List.all_eq_true.mp hall b hb
            rw [ha]; simpa using this
        · cases h
      · cases h
    · cases h

/-- `mathSend` は `Libm.names` の関数を `Libm.call` に回す。 -/
theorem mathSend_libm {f : String} (hf : f ∈ Libm.names) (x : Float.Model) :
    mathSend f (.float x) = mathLibmE f x := by
  simp only [Libm.names, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mathSend, mathArg, mathSend1]

/-- `Math.expm1(x)` が値 `r` を返すなら、`r` は `e^x - 1` を囲む区間から求めた、正しく丸めた値（ほかの関数も `libm_settle_val` から
同じように出る）。 -/
theorem mathSend_expm1_nearest {x r : Float.Model} {s : Sign} {m : Nat} {e : Int} {h' : _} (hx : x.unpack = .finite s m e h')
    (h : mathSend "expm1" (.float x) = .ok (.float r)) :
    MathReal.nearest (MathReal.expm1I (s.apply m) e) = some r := by
  rw [mathSend_libm (by simp [Libm.names])] at h
  simp only [mathLibmE, Libm.names, Libm.call, hx, Libm.finite] at h
  cases hs : Libm.settle (Libm.expm1C x) (MathReal.expm1I (s.apply m) e) with
  | val y =>
    simp [hs] at h
    exact h ▸ (libm_settle_val hs).1
  | domain => simp [hs] at h
  | unknown => simp [hs] at h

/-- ±0.0 の値: 奇関数と `expm1`・`log1p` は符号を残し、`cosh`・`erfc` は 1.0、`log10` は -Infinity。 -/
theorem mathSend_libm_zero (s : Sign) (x : Float.Model) (h : x.unpack = .zero s) :
    (∀ f ∈ ["sinh", "tanh", "asinh", "atanh", "cbrt", "expm1", "log1p", "erf"], mathSend f (.float x) = .ok (.float x)) ∧
    mathSend "cosh" (.float x) = .ok (.float Libm.one) ∧ mathSend "erfc" (.float x) = .ok (.float Libm.one) ∧
    mathSend "log10" (.float x) = .ok (.float (-Float.Model.inf)) := by
  refine ⟨fun f hf => ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mathSend, mathArg, mathSend1, mathLibmE, Libm.names, Libm.call, h, Libm.atZero]
  all_goals simp [mathSend, mathArg, mathSend1, mathLibmE, Libm.names, Libm.call, h, Libm.atZero]

/-- 負の有限の値の `log10` と、1 より小さい `acosh`、絶対値が 1 より大きい `atanh`、-1 より小さい `log1p` は `Math::DomainError`。 -/
theorem mathSend_libm_domain (x : Float.Model) {s : Sign} {m : Nat} {e : Int} {h' : _} (h : x.unpack = .finite s m e h') :
    (s = .negative → mathSend "log10" (.float x) =
      .error (.exc "Math::DomainError" "Numerical argument is out of domain - log10")) ∧
    (s = .negative ∨ absCmpOne m e = .lt → mathSend "acosh" (.float x) =
      .error (.exc "Math::DomainError" "Numerical argument is out of domain - acosh")) ∧
    (absCmpOne m e = .gt → mathSend "atanh" (.float x) =
      .error (.exc "Math::DomainError" "Numerical argument is out of domain - atanh")) ∧
    (s = .negative ∧ absCmpOne m e = .gt → mathSend "log1p" (.float x) =
      .error (.exc "Math::DomainError" "Numerical argument is out of domain - log1p")) := by
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_, fun ⟨hs, hg⟩ => ?_⟩
  · subst hs
    simp [mathSend, mathArg, mathSend1, mathLibmE, Libm.names, Libm.call, h, Libm.finite]; rfl
  · rw [mathSend_libm (by simp [Libm.names])]
    have : Libm.finite "acosh" x s m e = .domain := by
      rcases hs with rfl | hs
      · simp [Libm.finite]
      · simp [Libm.finite, hs]
    simp [mathLibmE, Libm.names, Libm.call, h, this]; rfl
  · simp [mathSend, mathArg, mathSend1, mathLibmE, Libm.names, Libm.call, h, Libm.finite, hs]; rfl
  · subst hs
    simp [mathSend, mathArg, mathSend1, mathLibmE, Libm.names, Libm.call, h, Libm.finite, hg]; rfl

/-- `n!`。 -/
def mathFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * mathFact n

/-- 23 より小さい `n` で `Math.gamma(n + 1)` は `n!`（どれも binary64 でちょうど表せる）。 -/
theorem mathSend_gamma_fact : ∀ n : Nat, n < 23 →
    mathSend "gamma" (.int (n + 1)) = .ok (.float (Float.Model.ofNat (mathFact n))) := by
  intro n hn
  have : n ∈ List.range 23 := List.mem_range.mpr hn
  revert n
  exact fun n hn hm => by
    simp only [List.range, List.range.loop, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> rfl

/-- `Math.lgamma` の1と2での値は 0.0。 -/
theorem mathSend_lgamma_one_two :
    mathSend "lgamma" (.int 1) = .ok (.float posZero) ∧ mathSend "lgamma" (.int 2) = .ok (.float posZero) ∧
    mathSend "%lgamma_sign" (.int 1) = .ok (.int 1) := ⟨rfl, rfl, rfl⟩

end SpinelSem
