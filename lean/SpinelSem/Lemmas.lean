import SpinelSem.EvalEqns

namespace SpinelSem

/-!
# 評価器についての小さな補題

将来の「値が int64 に収まるなら CRuby モードと Spinel モードの結果が一致する」定理の部品。
-/

/-- 範囲内の値なら、Spinel モードの検査は CRuby モードと同じ結果になる。 -/
theorem IntMode.check_spinel_eq_cruby {n : Int} (h : inInt64 n = true) (op : String) :
    IntMode.spinel.check op n = IntMode.cruby.check op n := by
  simp [IntMode.check, h]

/-- 範囲内のリテラルなら、両モードで同じ値になる。 -/
theorem evalLit_spinel_eq_cruby {n : Int} (h : inInt64 n = true) :
    evalLit .spinel n = evalLit .cruby n := by
  rfl

/-- CRuby モードの検査は失敗しない。 -/
theorem IntMode.check_cruby (op : String) (n : Int) :
    IntMode.cruby.check op n = .ok (.int n) := SpinelSem.check_cruby op n

/-- Ruby の真偽判定: 偽になるのは false と nil だけ。 -/
theorem Value.truthy_eq_false_iff (v : Value) :
    v.truthy = false ↔ v = .bool false ∨ v = .nil := by
  cases v with
  | int n => simp [Value.truthy]
  | bool b => cases b <;> simp [Value.truthy]
  | nil => simp [Value.truthy]
  | str s => simp [Value.truthy]
  | obj c fs => simp [Value.truthy]
  | ref c a => simp [Value.truthy]
  | float f => simp [Value.truthy]
  | range a b x => simp [Value.truthy]
  | frange a b x => simp [Value.truthy]
  | sym s => simp [Value.truthy]
  | exc c m => simp [Value.truthy]

end SpinelSem
