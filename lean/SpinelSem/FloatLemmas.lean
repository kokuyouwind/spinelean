import SpinelSem.RubyMLemmas
import SpinelSem.HeapLemmas
import SpinelSem.StringLemmas

/-!
# BalasRuby 段階6: Float を使う仕様の証明の補題

`Specs/NewtonSqrt.lean・Specs/Stats.lean` の証明で使う、Float の値を含む計算の書き換え（docs/decisions/2026-11-30-float.md）。
仕様は `Float.Model` の演算（`+`・`-`・`*`・`/`、IEEE の round-to-nearest-even）で書き、誤差の解析はしない。
具体的な値の計算（`floatLit 20 (-1) = intToFloat 2` など）は `decide +kernel` で示す（カーネルが `Float.Model` の定義を計算する）。
-/

namespace SpinelSem

section Run
variable {c : Ctx} {st : St}

theorem floatLitM_run (m : Nat) (e : Int) : floatLitM m e c st = (.ok (.float (floatLit m e)), st) := rfl

end Run

/-! ## 二項演算 -/

section BinOp
variable {mode : IntMode}

@[simp] theorem evalBinOp_ff_add (a b : Float.Model) : evalBinOp mode .add (.float a) (.float b) = .ok (.float (a + b)) := rfl
@[simp] theorem evalBinOp_ff_sub (a b : Float.Model) : evalBinOp mode .sub (.float a) (.float b) = .ok (.float (a - b)) := rfl
@[simp] theorem evalBinOp_ff_mul (a b : Float.Model) : evalBinOp mode .mul (.float a) (.float b) = .ok (.float (a * b)) := rfl
@[simp] theorem evalBinOp_ff_div (a b : Float.Model) : evalBinOp mode .div (.float a) (.float b) = .ok (.float (a / b)) := rfl

/-- Integer と Float の四則演算は、Integer を Float にしてから計算する。 -/
@[simp] theorem evalBinOp_if_add (n : Int) (b : Float.Model) :
    evalBinOp mode .add (.int n) (.float b) = .ok (.float (intToFloat n + b)) := rfl
@[simp] theorem evalBinOp_if_sub (n : Int) (b : Float.Model) :
    evalBinOp mode .sub (.int n) (.float b) = .ok (.float (intToFloat n - b)) := rfl
@[simp] theorem evalBinOp_if_mul (n : Int) (b : Float.Model) :
    evalBinOp mode .mul (.int n) (.float b) = .ok (.float (intToFloat n * b)) := rfl
@[simp] theorem evalBinOp_if_div (n : Int) (b : Float.Model) :
    evalBinOp mode .div (.int n) (.float b) = .ok (.float (intToFloat n / b)) := rfl
@[simp] theorem evalBinOp_fi_add (a : Float.Model) (n : Int) :
    evalBinOp mode .add (.float a) (.int n) = .ok (.float (a + intToFloat n)) := rfl
@[simp] theorem evalBinOp_fi_sub (a : Float.Model) (n : Int) :
    evalBinOp mode .sub (.float a) (.int n) = .ok (.float (a - intToFloat n)) := rfl
@[simp] theorem evalBinOp_fi_mul (a : Float.Model) (n : Int) :
    evalBinOp mode .mul (.float a) (.int n) = .ok (.float (a * intToFloat n)) := rfl
@[simp] theorem evalBinOp_fi_div (a : Float.Model) (n : Int) :
    evalBinOp mode .div (.float a) (.int n) = .ok (.float (a / intToFloat n)) := rfl

/-- Float 同士の比較は IEEE の比較（NaN を含めば false）。 -/
@[simp] theorem evalBinOp_ff_lt (a b : Float.Model) :
    evalBinOp mode .lt (.float a) (.float b) = .ok (.bool (ordLt (cmpFloat a b))) := rfl
@[simp] theorem evalBinOp_ff_eq (a b : Float.Model) :
    evalBinOp mode .eq (.float a) (.float b) = .ok (.bool (ordEq (cmpFloat a b))) := rfl

end BinOp

/-! ## 組み込みのメソッド -/

section Send
variable {c : Ctx} {st : St}

theorem dispatch_float (call : Callee) (f : Float.Model) (g : String) (vs : List Value)
    (hb : isBuiltinMethod "Float" g = true) :
    dispatch call (.float f) g vs c st = liftE st (evalSend c.mode (.float f) g vs) := dispatchO_float _ _ _ _ _ _ hb

@[simp] theorem evalSend_int_to_f (mode : IntMode) (n : Int) :
    evalSend mode (.int n) "to_f" [] = .ok (.float (intToFloat n)) := rfl

@[simp] theorem truthy_float (f : Float.Model) : (Value.float f).truthy = true := rfl

@[simp] theorem Value.putsLine_float (f : Float.Model) : (Value.float f).putsLine = floatToS f := rfl

end Send

/-- 実行結果の等しさを、stdout と失敗の等しさに分ける（どちらも決定可能なので、具体的なプログラムは `decide +kernel` で計算できる）。 -/
theorem RunResult.ext' {r s : RunResult} (h1 : r.stdout = s.stdout) (h2 : r.error = s.error) : r = s := by
  cases r; cases s; simp_all

attribute [rubym] floatLitM_run dispatch_float evalSend_int_to_f truthy_float Value.putsLine_float
  evalBinOp_ff_add evalBinOp_ff_sub evalBinOp_ff_mul evalBinOp_ff_div
  evalBinOp_if_add evalBinOp_if_sub evalBinOp_if_mul evalBinOp_if_div
  evalBinOp_fi_add evalBinOp_fi_sub evalBinOp_fi_mul evalBinOp_fi_div
  evalBinOp_ff_lt evalBinOp_ff_eq

end SpinelSem
