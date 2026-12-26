import SpinelSem.EvalEqns
import SpinelSem.KernelConvLemmas

/-!
# Kernel の変換関数の続き: Float の文字列、exception: false、ユーザーのオブジェクト

docs/decisions/2026-12-14-kernel-conversions-more.md。

- `cstrToDbl_underscore`・`cstrToDbl_trailing_dot`・`cstrToDbl_to_f_prefix`・`cstrToDbl_buf_truncate`: 文字列の読み取りの例
  （`_` を除いて読み直す、`"1."` は読める、`to_f` は読めるところまで、読み直しの写しは 60 文字まで）
- `dispatchO_float_str`・`dispatchO_float_nx_bad`・`dispatchO_integer_nx_bad`: `Float(s)` は `cstrToDbl` で読んだ値、
  `exception: false` なら読めない文字列は nil
- `dispatchO_integer_user_to_int`・`dispatchO_integer_user_to_i`・`dispatchO_array_user_none`: ユーザーのオブジェクトの
  `Integer(o)` は `to_int` が Integer を返せばその値、`to_int`・`to_str` がなければ `to_i` の値、`Array(o)` は `to_ary`・`to_a`
  がなければ `[o]`
-/

namespace SpinelSem

/-- `"1_000.5"`: 最初の `strtod` は `_` で止まるので、`_` を除いた写し `"1000.5"` を読み直す。 -/
theorem cstrToDbl_underscore : cstrToDbl isRubySpace true "1_000.5".toList = .ok (floatLit 10005 (-1)) := by
  rfl

/-- `"1."`: 小数点の後ろに数字がなくても小数点までは読み、全体を読んだことになる。 -/
theorem cstrToDbl_trailing_dot : cstrToDbl isRubySpace true "1.".toList = .ok (floatLit 1 0) := by
  rfl

/-- `"12abc".to_f`: 読めるところまで読む。 -/
theorem cstrToDbl_to_f_prefix : cstrToDbl isRubySpace false "12abc".toList = .ok (floatLit 12 0) := by
  rfl

/-- 後ろに空白のある 70 桁の数字の並び: 読み直しの写しは 60 文字までなので、後ろの 10 桁が落ちる（CRuby の挙動）。 -/
theorem cstrToDbl_buf_truncate :
    cstrToDbl isRubySpace true ((List.replicate 70 '1') ++ [' ']) = .ok (floatLit ((10 ^ 60 - 1) / 9) 0) := by
  rfl

/-- `Float(s)`: NUL を含まない s を `cstrToDbl` で読めれば、その値。 -/
theorem dispatchO_float_str (mode : IntMode) (inv : String → List Value → St → Outcome Value) (s : String) (st : St)
    (hnul : '\x00' ∉ s.toList) {x : Float.Model} (h : cstrToDbl isRubySpace true s.toList = .ok x) :
    dispatchO mode inv .nil "%conv" [.str "Float", .str s] st = (.ok (.float x), st) := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO, floatConvE, strFloatConv, strDeref, hnul, h,
    liftE]

/-- `Float(s, exception: false)`: 読めない文字列は nil。 -/
theorem dispatchO_float_nx_bad (mode : IntMode) (inv : String → List Value → St → Outcome Value) (s : String) (st : St)
    (hnul : '\x00' ∉ s.toList) (h : cstrToDbl isRubySpace true s.toList = .bad) {q : String} (hq : strInspect? s = some q) :
    dispatchO mode inv .nil "%conv" [.str "Float?", .str s] st = (.ok .nil, st) := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO, floatConvE, strFloatConv, strDeref, hnul, h, hq,
    convOrNil, liftE]

/-- `Integer(s, exception: false)`: 読めない文字列は nil。 -/
theorem dispatchO_integer_nx_bad (mode : IntMode) (inv : String → List Value → St → Outcome Value) (s : String) (st : St)
    (hnul : '\x00' ∉ s.toList) (h : strictInum isRubySpace 0 s.toList = .bad) {q : String} (hq : strInspect? s = some q) :
    dispatchO mode inv .nil "%conv" [.str "Integer?", .str s] st = (.ok .nil, st) := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO, intConvE, strIntConv, strDeref, hnul, h, hq,
    convOrNil, liftE]

/-- ユーザーのオブジェクトの `Integer(o)`: `to_int` が Integer を返せばその値。 -/
theorem dispatchO_integer_user_to_int (mode : IntMode) (inv : String → List Value → St → Outcome Value) {v : Value}
    {c : String} (hv : convUserObj v = some c) (st : St) {n : Int} {s : St}
    (h : inv (methodKey c "to_int") [v] st = (.ok (.int n), s)) :
    dispatchO mode inv .nil "%conv" [.str "Integer", v] st = (.ok (.int n), s) := by
  simp [dispatchO, convO, convKind, hv, userConvO, convChain, convCallO, h]

/-- ユーザーのオブジェクトの `Integer(o)`: `to_int`・`to_str` がなく、`to_i` が Integer を返せばその値。 -/
theorem dispatchO_integer_user_to_i (mode : IntMode) (inv : String → List Value → St → Outcome Value) {v : Value}
    {c : String} (hv : convUserObj v = some c) (st : St) (h1 : convCallO mode inv c "to_int" v st = none)
    (h2 : convCallO mode inv c "to_str" v st = none) {n : Int} {s : St}
    (h : inv (methodKey c "to_i") [v] st = (.ok (.int n), s)) :
    dispatchO mode inv .nil "%conv" [.str "Integer", v] st = (.ok (.int n), s) := by
  have h3 : convCallO mode inv c "to_i" v st = some (.ok (.int n), s) := by simp [convCallO, h]
  simp [dispatchO, convO, convKind, hv, userConvO, convChain, h1, h2, h3]

/-- ユーザーのオブジェクトの `Array(o)`: `to_ary`・`to_a` がなければ `[o]`。 -/
theorem dispatchO_array_user_none (mode : IntMode) (inv : String → List Value → St → Outcome Value) {v : Value}
    {c : String} (hv : convUserObj v = some c) (st : St) (h1 : convCallO mode inv c "to_ary" v st = none)
    (h2 : convCallO mode inv c "to_a" v st = none) :
    dispatchO mode inv .nil "%conv" [.str "Array", v] st = allocO "Array" (.arr [v]) st := by
  simp [dispatchO, convO, convKind, hv, userConvO, convChain, h1, h2]

end SpinelSem
