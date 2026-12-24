import SpinelSem.EvalEqns

/-! # 数と Rational・Complex を比べる `==`

`harness/ast.rb` は、Rational・Complex を作ると文面からわかるプログラムの `==` を `Expr.opCall` に読む。ここで扱うのは、二項演算の形の
`==`（`evalBinOp`）と、配列・Hash・Struct の `==` や `count`・`include?` が中で使う比べ方。

- `evalBinOp_eq_mixed_comm`: 数と Rational・Complex の `==` は、左右を入れ替えても同じ
- `evalBinOp_ne_mixed`: `!=` は `==` の否定（例外も同じ）
- `evalBinOp_eq_int_rat`: Integer と Rational は、分母が 1 で分子が同じときだけ等しい

決定の記録は docs/decisions/2026-12-24-num-object-equality.md。
-/

namespace SpinelSem

/-- 数と Rational・Complex の `==` は、左右を入れ替えても同じ。 -/
theorem evalBinOp_eq_mixed_comm (m : IntMode) {v w : Value} (h : numMixed v w = true) :
    evalBinOp m .eq v w = evalBinOp m .eq w v := by
  cases v <;> cases w <;> simp_all [numMixed] <;> rcases h with rfl | rfl <;>
    simp [evalBinOp, floatBinOp, numMixedEqE, Value.isObj]

/-- 数と Rational・Complex の `!=` は、`==` の否定。 -/
theorem evalBinOp_ne_mixed (m : IntMode) {v w : Value} (h : numMixed v w = true) :
    evalBinOp m .ne v w = (evalBinOp m .eq v w).map (fun b => .bool !b.truthy) := by
  cases v <;> cases w <;> simp_all [numMixed] <;> rcases h with rfl | rfl <;>
    simp only [evalBinOp, floatBinOp, Value.isObj, numMixed, strValRef] <;> simp <;>
    generalize numMixedEqE _ _ = r <;> rcases r with _ | _ | _ <;> rfl

/-- Integer と Rational は、既約分数の分母が 1 で分子が同じときだけ等しい。 -/
theorem evalBinOp_eq_int_rat (m : IntMode) (k n d : Int) (fs : List (String × Value))
    (h : ratParts? (.obj "Rational" fs) = some (n, d)) :
    evalBinOp m .eq (.int k) (.obj "Rational" fs) = .ok (.bool (decide (d = 1 ∧ n = k))) := by
  simp [evalBinOp, numMixedEqE, numObjEqE, h, numRatEqE, Value.isObj, Except.map]

end SpinelSem
