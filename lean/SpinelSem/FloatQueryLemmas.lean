import SpinelSem.FloatLemmas

/-!
# Float の問い合わせと割り算の仲間の補題

docs/decisions/2026-12-11-float-queries.md。`floatSendMore` のメソッドを `evalSend` に当てた形と、仕様に使う性質
（`positive?`・`negative?`・`nan?` は `x <=> 0.0` の結果で決まる、`finite?` は NaN でも無限大でもないこと）。
`Float.Model` の性質は、`unpack` した形の場合分けで示す。値を返すだけのものは `simp` の集合 `rubym` に入れる。
-/

namespace SpinelSem

open Float.Model (UnpackedFloat)

section Send
variable {m : IntMode}

@[rubym] theorem evalSend_float_abs (x : Float.Model) : evalSend m (.float x) "abs" [] = .ok (.float x.abs) := rfl
@[rubym] theorem evalSend_float_magnitude (x : Float.Model) :
    evalSend m (.float x) "magnitude" [] = .ok (.float x.abs) := rfl
@[rubym] theorem evalSend_float_zero (x : Float.Model) : evalSend m (.float x) "zero?" [] = .ok (.bool (isZero x)) := rfl
@[rubym] theorem evalSend_float_positive (x : Float.Model) :
    evalSend m (.float x) "positive?" [] = .ok (.bool (Float.Model.lt posZero x)) := rfl
@[rubym] theorem evalSend_float_negative (x : Float.Model) :
    evalSend m (.float x) "negative?" [] = .ok (.bool (Float.Model.lt x posZero)) := rfl
@[rubym] theorem evalSend_float_nonzero (x : Float.Model) :
    evalSend m (.float x) "nonzero?" [] = .ok (if isZero x then .nil else .float x) := rfl
@[rubym] theorem evalSend_float_integer (x : Float.Model) : evalSend m (.float x) "integer?" [] = .ok (.bool false) := rfl
@[rubym] theorem evalSend_float_finite (x : Float.Model) : evalSend m (.float x) "finite?" [] = .ok (.bool x.isFinite) := rfl
@[rubym] theorem evalSend_float_infinite (x : Float.Model) :
    evalSend m (.float x) "infinite?" [] = .ok (if x.isInf then .int (if Float.Model.lt x posZero then -1 else 1) else .nil) := rfl
@[rubym] theorem evalSend_float_nan (x : Float.Model) : evalSend m (.float x) "nan?" [] = .ok (.bool x.isNaN) := rfl
@[rubym] theorem evalSend_float_abs2 (x : Float.Model) : evalSend m (.float x) "abs2" [] = .ok (.float (x * x)) := rfl
@[rubym] theorem evalSend_float_next_float (x : Float.Model) :
    evalSend m (.float x) "next_float" [] = .ok (.float (floatNextUp x)) := rfl
@[rubym] theorem evalSend_float_prev_float (x : Float.Model) :
    evalSend m (.float x) "prev_float" [] = .ok (.float (floatNextDown x)) := rfl
theorem evalSend_float_to_int (x : Float.Model) : evalSend m (.float x) "to_int" [] = floatToInt m .trunc x := rfl
theorem evalSend_float_fdiv (x : Float.Model) (w : Value) : evalSend m (.float x) "fdiv" [w] = evalBinOp m .div (.float x) w := rfl
theorem evalSend_float_quo (x : Float.Model) (w : Value) : evalSend m (.float x) "quo" [w] = evalBinOp m .div (.float x) w := rfl
theorem evalSend_float_modulo (x : Float.Model) (w : Value) :
    evalSend m (.float x) "modulo" [w] = evalBinOp m .mod (.float x) w := rfl
theorem evalSend_float_div (x : Float.Model) (w : Value) : evalSend m (.float x) "div" [w] = floatDivE m x w := rfl
theorem evalSend_float_remainder (x : Float.Model) (w : Value) :
    evalSend m (.float x) "remainder" [w] = floatRemainderE m x w := rfl

end Send

/-! ## 0.0 との比較 -/

theorem unpack_posZero : posZero.unpack = .zero .positive := rfl

/-- `x.nan?` は、`x <=> 0.0` が nil になること。 -/
theorem isNaN_eq_cmp_none (x : Float.Model) : x.isNaN = (cmpFloat x posZero).isNone := by
  unfold Float.Model.isNaN cmpFloat Float.Model.compare
  rw [unpack_posZero]
  cases x.unpack with
  | infinity s => cases s <;> rfl
  | notANumber => rfl
  | zero s => cases s <;> rfl
  | finite s _ _ _ => cases s <;> rfl

/-- `x.positive?` は、`x <=> 0.0` が 1 になること。 -/
theorem lt_posZero_left (x : Float.Model) : Float.Model.lt posZero x = (cmpFloat x posZero == some .gt) := by
  unfold Float.Model.lt cmpFloat Float.Model.compare
  rw [unpack_posZero]
  cases x.unpack with
  | infinity s => cases s <;> rfl
  | notANumber => rfl
  | zero s => cases s <;> rfl
  | finite s _ _ _ => cases s <;> rfl

/-- `x.negative?` は、`x <=> 0.0` が -1 になること。 -/
theorem lt_posZero_right (x : Float.Model) : Float.Model.lt x posZero = (cmpFloat x posZero == some .lt) := by
  unfold Float.Model.lt cmpFloat Float.Model.compare
  rw [unpack_posZero]
  cases x.unpack with
  | infinity s => cases s <;> rfl
  | notANumber => rfl
  | zero s => cases s <;> rfl
  | finite s _ _ _ => cases s <;> rfl

/-- `x.finite?` は、NaN でも無限大でもないこと。 -/
theorem isFinite_eq (x : Float.Model) : x.isFinite = (!x.isNaN && !x.isInf) := by
  unfold Float.Model.isFinite Float.Model.isNaN Float.Model.isInf
  cases x.unpack with
  | infinity s => rfl
  | notANumber => rfl
  | zero s => rfl
  | finite s _ _ _ => rfl

/-! ## 隣の値の例

`next_float`・`prev_float` の値を、ビット列の計算でカーネルに確かめさせた例。`1.0` の隣は `1.0 + 2^-52`、`0.0` の隣は最小の非正規化数、
最大の有限の値の隣は無限大、その逆も戻る。 -/

theorem nextUp_one : floatNextUp (floatLit 1 0) = floatLit 1 0 + Float.Model.ofBits 0x3CB0000000000000 := by decide +kernel
theorem nextDown_nextUp_one : floatNextDown (floatNextUp (floatLit 1 0)) = floatLit 1 0 := by decide +kernel
theorem nextUp_zero : floatNextUp posZero = Float.Model.ofBits 1 := by decide +kernel
theorem nextUp_max : floatNextUp (Float.Model.ofBits 0x7FEFFFFFFFFFFFFF) = Float.Model.inf := by decide +kernel
theorem nextDown_inf : floatNextDown Float.Model.inf = Float.Model.ofBits 0x7FEFFFFFFFFFFFFF := by decide +kernel
theorem nextDown_zero : floatNextDown posZero = -(Float.Model.ofBits 1) := by decide +kernel

end SpinelSem
