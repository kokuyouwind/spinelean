import SpinelSem.FloatLemmas

/-!
# BalasRuby 段階9: Float の `%` と `round(n)` を使う仕様の証明の補題

`FloatModExamples.lean` の証明で使う書き換え（docs/decisions/2026-11-30-float-mod-round.md）。
-/

namespace SpinelSem

/-- 倍精度が NaN か。 -/
def isNaNF (f : Float.Model) : Bool :=
  match f.unpack with
  | .notANumber => true
  | _ => false

/-- 右辺が 0 でも NaN でもなければ、`Float#%` は fmod と符号の合わせで値を返す（例外にならない）。 -/
theorem floatMod_of_ne (cr : Bool) (x y : Float.Model) (hz : isZero y = false) (hn : isNaNF y = false) :
    floatMod cr x y = some (if modNeedsAdjust cr (cFmod x y) y then cFmod x y + y else cFmod x y) := by
  unfold floatMod
  split <;> simp_all [isZero, isNaNF]
  split <;> rfl

section BinOp
variable {mode : IntMode}

theorem evalBinOp_ff_mod_of {a b r : Float.Model} (h : floatMod (decide (mode = .cruby)) a b = some r) :
    evalBinOp mode .mod (.float a) (.float b) = .ok (.float r) := by
  simp [evalBinOp, floatBinOp, Value.toFloat?, h]

theorem evalBinOp_if_mod_of {n : Int} {b r : Float.Model} (h : floatMod (decide (mode = .cruby)) (intToFloat n) b = some r) :
    evalBinOp mode .mod (.int n) (.float b) = .ok (.float r) := by
  simp [evalBinOp, floatBinOp, Value.toFloat?, h]

@[simp] theorem evalBinOp_ff_gt (a b : Float.Model) :
    evalBinOp mode .gt (.float a) (.float b) = .ok (.bool (ordGt (cmpFloat a b))) := rfl

@[simp] theorem evalSend_float_round (f : Float.Model) (nd : Int) :
    evalSend mode (.float f) "round" [.int nd] = floatRoundN mode f nd := rfl

end BinOp

end SpinelSem
