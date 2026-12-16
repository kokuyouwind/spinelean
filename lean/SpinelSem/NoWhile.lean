import SpinelSem.Lift

namespace SpinelSem.DSL

/-!
# DSL から生成したプログラムは `while` を含まない

`runProgram` は「Spinel モードで `while` を含むプログラムのオーバーフローは意味論の対象外」という
後処理を持つ（`spinelPromotion`、docs/decisions/2026-11-30-while.md）。DSL（`RecFn` / `GenFn`）から
生成したプログラムは `while` を含まないので、後処理は何もしない（`runProgram_of_noWhile`）。
-/

open SpinelSem (Expr)

mutual
theorem IExpr.toExpr_noWhile {r : Expr} (hr : r.hasWhile = false) :
    (e : IExpr) → (e.toExpr r).hasWhile = false
  | .lit _ | .var _ => rfl
  | .add a b | .sub a b | .mul a b => by
    simp [IExpr.toExpr, Expr.hasWhile, a.toExpr_noWhile hr, b.toExpr_noWhile hr]
  | .ite c t e => by
    simp [IExpr.toExpr, Expr.hasWhile, c.toExpr_noWhile hr, t.toExpr_noWhile hr, e.toExpr_noWhile hr]
  | .recur => hr

theorem BExpr.toExpr_noWhile {r : Expr} (hr : r.hasWhile = false) :
    (c : BExpr) → (c.toExpr r).hasWhile = false
  | .lt a b | .le a b | .eq a b => by
    simp [BExpr.toExpr, Expr.hasWhile, a.toExpr_noWhile hr, b.toExpr_noWhile hr]
end

theorem hasWhileList_map_int (xs : List Int) : Expr.hasWhileList (xs.map Expr.int) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Expr.hasWhileList, Expr.hasWhile, ih]

theorem hasWhileList_map_nil (as : List IExpr) :
    Expr.hasWhileList (as.map (·.toExpr .nil)) = false := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [Expr.hasWhileList, ih, a.toExpr_noWhile (r := .nil) rfl]

theorem RecFn.program_noWhile (f : RecFn) (n : Nat) (xs : List Int) :
    Program.hasWhile (f.program n xs) = false := by
  have hr : f.recCall.hasWhile = false := by
    simp [RecFn.recCall, Expr.hasWhile, Expr.hasWhileList, hasWhileList_map_nil]
  have hb := f.base.toExpr_noWhile (r := .nil) rfl
  have hs := f.step.toExpr_noWhile hr
  simp [Program.hasWhile, RecFn.program, RecFn.codegen, TopStmt.hasWhile, Expr.hasWhile,
    Expr.hasWhileList, hb, hs, hasWhileList_map_int]

mutual
theorem GExpr.toExpr_noWhile (fn : String) : (e : GExpr) → (e.toExpr fn).hasWhile = false
  | .lit _ | .var _ => rfl
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b => by
    simp [GExpr.toExpr, Expr.hasWhile, a.toExpr_noWhile fn, b.toExpr_noWhile fn]
  | .ite c t e => by
    simp [GExpr.toExpr, Expr.hasWhile, c.toExpr_noWhile fn, t.toExpr_noWhile fn, e.toExpr_noWhile fn]
  | .call as => by simp [GExpr.toExpr, Expr.hasWhile, as.toExprs_noWhile fn]

theorem GCond.toExpr_noWhile (fn : String) : (c : GCond) → (c.toExpr fn).hasWhile = false
  | .lt a b | .le a b | .eq a b => by
    simp [GCond.toExpr, Expr.hasWhile, a.toExpr_noWhile fn, b.toExpr_noWhile fn]

theorem GArgs.toExprs_noWhile (fn : String) : (as : GArgs) → Expr.hasWhileList (as.toExprs fn) = false
  | .nil => rfl
  | .cons a as => by
    simp [GArgs.toExprs, Expr.hasWhileList, a.toExpr_noWhile fn, as.toExprs_noWhile fn]
end

theorem GenFn.program_noWhile (f : GenFn) (xs : List Int) :
    Program.hasWhile (f.program xs) = false := by
  simp [Program.hasWhile, GenFn.program, GenFn.codegen, TopStmt.hasWhile, Expr.hasWhile,
    Expr.hasWhileList, f.body.toExpr_noWhile, hasWhileList_map_int]

theorem GenFn.programMany_noWhile (f : GenFn) (calls : List (List Int)) :
    Program.hasWhile (f.programMany calls) = false := by
  simp only [Program.hasWhile, GenFn.programMany, List.any_cons, List.any_map,
    TopStmt.hasWhile, GenFn.codegen, f.body.toExpr_noWhile, Bool.false_or, List.any_eq_false]
  intro xs _
  simp [Function.comp, TopStmt.hasWhile, Expr.hasWhile, Expr.hasWhileList, hasWhileList_map_int]

/-! ## DSL から生成したメソッドは、`return` を含む proc を書かない

本体に `return` を含む proc を書いたメソッドだけが、呼び出しの印を置く（`withHomeO`）。生成したメソッドは置かないので、
呼び出しはそれまでと同じ。 -/

mutual
theorem IExpr.toExpr_noProcRet {r : Expr} (hr : r.hasProcRet = false) :
    (e : IExpr) → (e.toExpr r).hasProcRet = false
  | .lit _ | .var _ => rfl
  | .add a b | .sub a b | .mul a b => by
    simp [IExpr.toExpr, Expr.hasProcRet, a.toExpr_noProcRet hr, b.toExpr_noProcRet hr]
  | .ite c t e => by
    simp [IExpr.toExpr, Expr.hasProcRet, c.toExpr_noProcRet hr, t.toExpr_noProcRet hr, e.toExpr_noProcRet hr]
  | .recur => hr

theorem BExpr.toExpr_noProcRet {r : Expr} (hr : r.hasProcRet = false) :
    (c : BExpr) → (c.toExpr r).hasProcRet = false
  | .lt a b | .le a b | .eq a b => by
    simp [BExpr.toExpr, Expr.hasProcRet, a.toExpr_noProcRet hr, b.toExpr_noProcRet hr]
end

theorem hasProcRetList_map_nil (as : List IExpr) :
    Expr.hasProcRetList (as.map (·.toExpr .nil)) = false := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [Expr.hasProcRetList, ih, a.toExpr_noProcRet (r := .nil) rfl]

theorem RecFn.codegen_noProcRet (f : RecFn) : f.codegen.body.hasProcRet = false := by
  have hr : f.recCall.hasProcRet = false := by
    simp [RecFn.recCall, Expr.hasProcRet, Expr.hasProcRetList, hasProcRetList_map_nil]
  have hb := f.base.toExpr_noProcRet (r := .nil) rfl
  have hs := f.step.toExpr_noProcRet hr
  simp [RecFn.codegen, Expr.hasProcRet, hb, hs]

mutual
theorem GExpr.toExpr_noProcRet (fn : String) : (e : GExpr) → (e.toExpr fn).hasProcRet = false
  | .lit _ | .var _ => rfl
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b => by
    simp [GExpr.toExpr, Expr.hasProcRet, a.toExpr_noProcRet fn, b.toExpr_noProcRet fn]
  | .ite c t e => by
    simp [GExpr.toExpr, Expr.hasProcRet, c.toExpr_noProcRet fn, t.toExpr_noProcRet fn, e.toExpr_noProcRet fn]
  | .call as => by simp [GExpr.toExpr, Expr.hasProcRet, as.toExprs_noProcRet fn]

theorem GCond.toExpr_noProcRet (fn : String) : (c : GCond) → (c.toExpr fn).hasProcRet = false
  | .lt a b | .le a b | .eq a b => by
    simp [GCond.toExpr, Expr.hasProcRet, a.toExpr_noProcRet fn, b.toExpr_noProcRet fn]

theorem GArgs.toExprs_noProcRet (fn : String) : (as : GArgs) → Expr.hasProcRetList (as.toExprs fn) = false
  | .nil => rfl
  | .cons a as => by
    simp [GArgs.toExprs, Expr.hasProcRetList, a.toExpr_noProcRet fn, as.toExprs_noProcRet fn]
end

theorem GenFn.codegen_noProcRet (f : GenFn) : f.codegen.body.hasProcRet = false :=
  f.body.toExpr_noProcRet f.name

/-- 生成したメソッドには可変長引数がない（`invokeDefO` を開くときに使う）。 -/
theorem GenFn.codegen_rest (f : GenFn) : f.codegen.rest = none := rfl

theorem RecFn.codegen_rest (f : RecFn) : f.codegen.rest = none := rfl

end SpinelSem.DSL
