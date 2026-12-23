import SpinelSem.EvalEqns

/-!
# rationalize(eps)・Hash#default=・Enumerator#inspect の補題

docs/decisions/2026-12-17-rationalize-eps.md。`Rational#rationalize(eps)` の本体が呼ぶ `nil.%rat_rationalize(分子, 分母, eps)` を
`ratRationalizeEpsE` に当てた形、eps が 0 なら自分（`nurat_rationalize` の `f_eqeq_p(a, b)`）、Float の eps も 0 なら Float の
`to_r` と同じ値、Hash の `default=`・`default_proc = nil` がヒープの既定値を書き換えること。
-/

namespace SpinelSem

variable {m : IntMode}

theorem evalSend_rat_rationalize (n d : Int) (e : Value) :
    evalSend m .nil "%rat_rationalize" [.int n, .int d, e] = ratRationalizeEpsE m n d e := rfl

/-- `Q.mk'` で作った分数は、0 を足しても引いても同じ。 -/
theorem Q_sub_add_zero (n : Int) (d : Nat) :
    FloatRat.Q.sub (FloatRat.Q.mk' n d) (FloatRat.Q.ofInt 0) = FloatRat.Q.add (FloatRat.Q.mk' n d) (FloatRat.Q.ofInt 0) := by
  simp [FloatRat.Q.sub, FloatRat.Q.add, FloatRat.Q.ofInt]

/-- eps が Integer の 0 なら `Rational#rationalize(eps)` は自分（Spinel モードでも範囲を調べない）。 -/
theorem ratRationalizeEpsE_int_zero (n d : Int) : ratRationalizeEpsE m n d (.int 0) = .ok (ratObj n d) := by
  simp [ratRationalizeEpsE, ratEpsEnds?, FloatRat.RatEnds.same, Q_sub_add_zero]

/-- `Float#rationalize(0)`（Integer の 0）は、0 以上か NaN でない x なら `to_r` と同じ値（`rb_flt_rationalize_with_prec` の
`f_eqeq_p(a, b)` で `float_to_r` に戻る）。x が有限なら端は等しい。 -/
theorem floatRationalizeEpsE_int_zero (x : Float.Model) (hneg : Float.Model.lt x posZero = false)
    (hsame : ordEq (cmpFloat x x) = true) :
    floatRationalizeEpsE m x (.int 0) =
      match floatRat x with
      | none => .error (.exc "FloatDomainError" (floatDomainMsg x))
      | some (n, d) => floatRatResult m n d := by
  have hs : (FloatRat.RatEnds.float x x).same = true := hsame
  simp only [floatRationalizeEpsE, floatEpsEnds?, hneg]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  split
  · rfl
  · next h => exact absurd (by simpa using hs) h

/-- `h.default = v` は既定値を v にして v を返す（String は対象外）。 -/
theorem hashSendMore_default_set (a : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (v : Value) (st : St)
    (hv : ∀ s, v ≠ .str s) :
    hashSendMore a es d n "default=" [v] st = (.ok v, st.setHeap a (.hash es v n)) := by
  show hashSetDefaultO a es d n "default=" [v] st = _
  cases v <;> first | rfl | exact absurd rfl (hv _)

/-- `h.default_proc = nil` は既定値を nil にして nil を返す。 -/
theorem hashSendMore_default_proc_nil (a : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (st : St) :
    hashSendMore a es d n "default_proc=" [.nil] st = (.ok .nil, st.setHeap a (.hash es .nil n)) := rfl

end SpinelSem
