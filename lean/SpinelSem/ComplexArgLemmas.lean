import SpinelSem.EvalEqns

/-!
# Complex の arg・abs と `**` の部品の補題

docs/decisions/2026-12-22-complex-pow-arg.md。`Complex#arg` の軸の上の値（丸めの余白に関係なく決まる）と、
`Complex#abs` の部品 `%hypot` が CRuby モードと Spinel モードで同じこと。
-/

namespace SpinelSem

/-- 虚部が ±0 で実部が 0 か正（`-0.0` でない）なら、`arg` は虚部そのもの（符号つきの 0）。 -/
theorem floatAtan2E_zero_pos (y x : Float.Model) (hy : isZero y = true) (hx : floatSignBit x = false) :
    floatAtan2E y x = .ok (.float y) := by
  simp [floatAtan2E, hy, hx]

/-- 虚部が ±0 で実部が負（か `-0.0`）なら、`arg` は ±π（符号は虚部の符号）。 -/
theorem floatAtan2E_zero_neg (y x : Float.Model) (hy : isZero y = true) (hx : floatSignBit x = true) :
    floatAtan2E y x = .ok (.float (if floatSignBit y then -floatPi else floatPi)) := by
  simp [floatAtan2E, hy, hx]

/-- 実部が ±0 で虚部が 0 でなければ、`arg` は ±π/2。 -/
theorem floatAtan2E_im_axis (y x : Float.Model) (hy : isZero y = false) (hx : isZero x = true) :
    floatAtan2E y x = .ok (.float (if floatSignBit y then -floatHalfPi else floatHalfPi)) := by
  simp [floatAtan2E, hy, hx]

/-- `Complex#abs` と `arg` の部品は、CRuby モードと Spinel モードで同じ値（どちらも C の `hypot`・`atan2`）。 -/
theorem hypot_atan2_mode (m m' : IntMode) (x y : Float.Model) :
    floatSendMore m x "%hypot" [.float y] = floatSendMore m' x "%hypot" [.float y] ∧
    floatSendMore m x "%atan2" [.float y] = floatSendMore m' x "%atan2" [.float y] :=
  have h (m : IntMode) : floatSendMore m x "%hypot" [.float y] = floatHypotE x y := rfl
  have a (m : IntMode) : floatSendMore m x "%atan2" [.float y] = floatAtan2E x y := rfl
  ⟨(h m).trans (h m').symm, (a m).trans (a m').symm⟩

end SpinelSem
