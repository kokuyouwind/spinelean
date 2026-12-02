import SpinelSem.FloatModLemmas

/-!
# 段階47: Float の `step` の性質

docs/decisions/2026-12-02-float-step.md。意味論の Float の `step`（`fstepO`）は、CRuby の `ruby_float_step` と同じく、
回数を先に計算して（`floatStepSize`）、`i` 回目の値を `i * unit + beg` で作り、終わりを越えたら終わりの値にする（`floatStepAt`）。

- `fstepNext_not_past_end`・`fstepNext_not_below_end`: ブロックに渡す値は、幅が 0 以上なら終わりを越えず、負なら終わりを下回らない
  （無限大の幅を除く。どれも IEEE の比較で）
- `floatStepSize_tenths`: `0.0.step(0.3, 0.1)` は 4 回（素朴に `(0.3 - 0.0) / 0.1` の床に 1 を足すと 3 回になる。
  CRuby は誤差 `err` を足してから床をとる）
-/

namespace SpinelSem

open Float.Model (UnpackedFloat)

/-- IEEE の `<` は反射的でない（NaN でも、どの値でも `a < a` は偽）。 -/
theorem floatModel_lt_irrefl (a : Float.Model) : Float.Model.lt a a = false := by
  unfold Float.Model.lt
  generalize a.unpack = u
  cases u with
  | notANumber => rfl
  | infinity s => cases s <;> rfl
  | zero s => cases s <;> rfl
  | finite s m e h =>
    cases s <;> simp [UnpackedFloat.lt, UnpackedFloat.compare, Ordering.then, Ordering.swap]

/-- 幅が有限で 0 でなく、0 以上（IEEE の `0 <= unit`）なら、`step` がブロックに渡す値 `v` は終わり `fin` を越えない（`fin < v` でない）。
幅が 0 の `step` は、ブロックを呼ぶ前に ArgumentError になる（`fstepO`）。 -/
theorem fstepNext_not_past_end {beg fin unit n : Float.Model} {i : Nat} {st : St} {v : Float.Model}
    (hinf : unit.isInf = false) (hz : isZero unit = false) (hu : Float.Model.le posZero unit = true)
    (h : fstepNext beg fin unit n i st = some (.float v)) : Float.Model.lt fin v = false := by
  unfold fstepNext floatStepAt at h
  simp only [hinf, hz, Bool.false_eq_true, ite_false, hu, ite_true] at h
  split at h
  · simp only [Option.map_some, Option.some.injEq, Value.float.injEq] at h
    subst h
    split
    · exact floatModel_lt_irrefl fin
    · rename_i hlt; simpa using hlt
  · simp at h

/-- 幅が有限で 0 でなく、負（IEEE の `0 <= unit` が偽）なら、`step` がブロックに渡す値 `v` は終わり `fin` を下回らない（`v < fin` でない）。 -/
theorem fstepNext_not_below_end {beg fin unit n : Float.Model} {i : Nat} {st : St} {v : Float.Model}
    (hinf : unit.isInf = false) (hz : isZero unit = false) (hu : Float.Model.le posZero unit = false)
    (h : fstepNext beg fin unit n i st = some (.float v)) : Float.Model.lt v fin = false := by
  unfold fstepNext floatStepAt at h
  simp only [hinf, hz, Bool.false_eq_true, ite_false, hu] at h
  split at h
  · simp only [Option.map_some, Option.some.injEq, Value.float.injEq] at h
    subst h
    split
    · exact floatModel_lt_irrefl fin
    · rename_i hlt; simpa using hlt
  · simp at h

/-- `0.0.step(0.3, 0.1)` の回数は 4（0.0・0.1・0.2・0.30000000000000004 を終わりの値に直した 0.3）。素朴な計算
`floor((0.3 - 0.0) / 0.1) + 1` は、`0.3 / 0.1` が `2.9999999999999996` なので 3 になる。CRuby と意味論は誤差 `err` を足してから床をとる。 -/
theorem floatStepSize_tenths :
    floatStepSize (floatLit 0 0) (floatLit 3 (-1)) (floatLit 1 (-1)) false = intToFloat 4 ∧
    floatFloor ((floatLit 3 (-1) - floatLit 0 0) / floatLit 1 (-1)) + floatOne = intToFloat 3 := by
  decide +kernel

end SpinelSem
