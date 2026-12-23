import SpinelSem.Codegen
import SpinelSem.Lift

namespace SpinelSem.DSL

/-!
# DSL から生成したプログラムは `while` を含まない

`runProgram` は「Spinel モードで `while` を含むプログラムのオーバーフローは意味論の対象外」という
後処理を持つ（`spinelPromotion`、docs/decisions/2026-11-30-while.md）。DSL（`RecFn` / `GenFn`）から
生成したプログラムは `while` を含まないので、後処理は何もしない（`runProgram_of_noWhile`）。
-/

open SpinelSem (Expr inInt64 int64Min int64Max)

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

/-! ## DSL から生成したプログラムは `rescue`・`ensure` を含まない（`runProgram_of_noWhile` の前提） -/

mutual
theorem IExpr.toExpr_noHandler {r : Expr} (hr : r.hasHandler = false) :
    (e : IExpr) → (e.toExpr r).hasHandler = false
  | .lit _ | .var _ => rfl
  | .add a b | .sub a b | .mul a b => by
    simp [IExpr.toExpr, Expr.hasHandler, a.toExpr_noHandler hr, b.toExpr_noHandler hr]
  | .ite c t e => by
    simp [IExpr.toExpr, Expr.hasHandler, c.toExpr_noHandler hr, t.toExpr_noHandler hr, e.toExpr_noHandler hr]
  | .recur => hr

theorem BExpr.toExpr_noHandler {r : Expr} (hr : r.hasHandler = false) :
    (c : BExpr) → (c.toExpr r).hasHandler = false
  | .lt a b | .le a b | .eq a b => by
    simp [BExpr.toExpr, Expr.hasHandler, a.toExpr_noHandler hr, b.toExpr_noHandler hr]
end

theorem hasHandlerList_map_nil (as : List IExpr) :
    Expr.hasHandlerList (as.map (·.toExpr .nil)) = false := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [Expr.hasHandlerList, ih, a.toExpr_noHandler (r := .nil) rfl]

theorem RecFn.program_noHandler (f : RecFn) (n : Nat) (xs : List Int) :
    Program.hasHandler (f.program n xs) = false := by
  have hr : f.recCall.hasHandler = false := by
    simp [RecFn.recCall, Expr.hasHandler, Expr.hasHandlerList, hasHandlerList_map_nil]
  have hb := f.base.toExpr_noHandler (r := .nil) rfl
  have hs := f.step.toExpr_noHandler hr
  simp [Program.hasHandler, RecFn.program, RecFn.codegen, TopStmt.hasHandler, MethodDef.hasHandler, Expr.hasHandler,
    Expr.hasHandlerList, hb, hs, hasHandlerList_map_int]

mutual
theorem GExpr.toExpr_noHandler (fn : String) : (e : GExpr) → (e.toExpr fn).hasHandler = false
  | .lit _ | .var _ => rfl
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b => by
    simp [GExpr.toExpr, Expr.hasHandler, a.toExpr_noHandler fn, b.toExpr_noHandler fn]
  | .ite c t e => by
    simp [GExpr.toExpr, Expr.hasHandler, c.toExpr_noHandler fn, t.toExpr_noHandler fn, e.toExpr_noHandler fn]
  | .call as => by simp [GExpr.toExpr, Expr.hasHandler, as.toExprs_noHandler fn]

theorem GCond.toExpr_noHandler (fn : String) : (c : GCond) → (c.toExpr fn).hasHandler = false
  | .lt a b | .le a b | .eq a b => by
    simp [GCond.toExpr, Expr.hasHandler, a.toExpr_noHandler fn, b.toExpr_noHandler fn]

theorem GArgs.toExprs_noHandler (fn : String) : (as : GArgs) → Expr.hasHandlerList (as.toExprs fn) = false
  | .nil => rfl
  | .cons a as => by
    simp [GArgs.toExprs, Expr.hasHandlerList, a.toExpr_noHandler fn, as.toExprs_noHandler fn]
end

theorem GenFn.program_noHandler (f : GenFn) (xs : List Int) :
    Program.hasHandler (f.program xs) = false := by
  simp [Program.hasHandler, GenFn.program, GenFn.codegen, TopStmt.hasHandler, MethodDef.hasHandler, Expr.hasHandler,
    Expr.hasHandlerList, f.body.toExpr_noHandler, hasHandlerList_map_int]

theorem GenFn.programMany_noHandler (f : GenFn) (calls : List (List Int)) :
    Program.hasHandler (f.programMany calls) = false := by
  simp only [Program.hasHandler, GenFn.programMany, List.any_cons, List.any_map,
    TopStmt.hasHandler, MethodDef.hasHandler, Expr.hasHandlerList, GenFn.codegen, f.body.toExpr_noHandler, Bool.false_or, List.any_eq_false]
  intro xs _
  simp [Function.comp, TopStmt.hasHandler, MethodDef.hasHandler, Expr.hasHandler, Expr.hasHandlerList, hasHandlerList_map_int]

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

/-! ## int64 の外のリテラルを含まない

Spinel モードの `spinelPromotion` は、int64 の外の整数リテラル（Bignum）を含むプログラムの RangeError も意味論の対象外にする
（docs/decisions/2026-12-18-bignum.md）。本体のリテラルと入力が int64 に収まれば、生成したプログラムはそうしたリテラルを含まない。 -/

mutual
theorem IExpr.toExpr_noBig {r : Expr} (hr : r.hasBigLit = false) :
    (e : IExpr) → (∀ n ∈ e.lits, inInt64 n = true) → (e.toExpr r).hasBigLit = false
  | .lit n, h => by simp [IExpr.toExpr, Expr.hasBigLit, h n (by simp [IExpr.lits])]
  | .var _, _ => rfl
  | .add a b, h | .sub a b, h | .mul a b, h => by
    simp only [IExpr.lits, List.mem_append] at h
    simp [IExpr.toExpr, Expr.hasBigLit, a.toExpr_noBig hr (fun n hn => h n (.inl hn)),
      b.toExpr_noBig hr (fun n hn => h n (.inr hn))]
  | .ite c t e, h => by
    simp only [IExpr.lits, List.mem_append] at h
    simp [IExpr.toExpr, Expr.hasBigLit, c.toExpr_noBig hr (fun n hn => h n (.inl (.inl hn))),
      t.toExpr_noBig hr (fun n hn => h n (.inl (.inr hn))), e.toExpr_noBig hr (fun n hn => h n (.inr hn))]
  | .recur, _ => hr

theorem BExpr.toExpr_noBig {r : Expr} (hr : r.hasBigLit = false) :
    (c : BExpr) → (∀ n ∈ c.lits, inInt64 n = true) → (c.toExpr r).hasBigLit = false
  | .lt a b, h | .le a b, h | .eq a b, h => by
    simp only [BExpr.lits, List.mem_append] at h
    simp [BExpr.toExpr, Expr.hasBigLit, a.toExpr_noBig hr (fun n hn => h n (.inl hn)),
      b.toExpr_noBig hr (fun n hn => h n (.inr hn))]
end

theorem hasBigLitList_map_int (xs : List Int) (h : ∀ x ∈ xs, inInt64 x = true) :
    Expr.hasBigLitList (xs.map Expr.int) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [Expr.hasBigLitList, Expr.hasBigLit, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem hasBigLitList_map_nil (as : List IExpr) (h : ∀ n ∈ as.flatMap IExpr.lits, inInt64 n = true) :
    Expr.hasBigLitList (as.map (·.toExpr .nil)) = false := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.mem_append] at h
    simp [Expr.hasBigLitList, ih (fun n hn => h n (.inr hn)), a.toExpr_noBig (r := .nil) rfl (fun n hn => h n (.inl hn))]

theorem RecFn.program_noBig (f : RecFn) (hl : f.LitsInRange) (n : Nat) (xs : List Int)
    (hn : inInt64 n = true) (hxs : ∀ x ∈ xs, inInt64 x = true) :
    Program.hasBigLit (f.program n xs) = false := by
  unfold RecFn.LitsInRange at hl
  simp only [List.mem_append] at hl
  have hr : f.recCall.hasBigLit = false := by
    simp [RecFn.recCall, Expr.hasBigLit, Expr.hasBigLitList, inInt64, int64Min, int64Max,
      hasBigLitList_map_nil f.recArgs (fun n hn => hl n (.inr hn))]
  have hb := f.base.toExpr_noBig (r := .nil) rfl (fun n hn => hl n (.inl (.inl hn)))
  have hs := f.step.toExpr_noBig hr (fun n hn => hl n (.inl (.inr hn)))
  have hi : ∀ x ∈ ((n : Int) :: xs), inInt64 x = true := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hn
    · exact hxs x hx
  have hn2 : (n : Int) ≤ 9223372036854775807 := by
    simp only [inInt64, int64Min, int64Max, Bool.and_eq_true] at hn
    exact of_decide_eq_true hn.2
  simp [Program.hasBigLit, RecFn.program, RecFn.codegen, TopStmt.hasBigLit, MethodDef.hasBigLit, Expr.hasBigLit,
    Expr.hasBigLitList, hb, hs, inInt64, int64Min, int64Max, hasBigLitList_map_int xs hxs, hn2]

mutual
theorem GExpr.toExpr_noBig (fn : String) :
    (e : GExpr) → (∀ n ∈ e.lits, inInt64 n = true) → (e.toExpr fn).hasBigLit = false
  | .lit n, h => by simp [GExpr.toExpr, Expr.hasBigLit, h n (by simp [GExpr.lits])]
  | .var _, _ => rfl
  | .add a b, h | .sub a b, h | .mul a b, h | .div a b, h | .mod a b, h => by
    simp only [GExpr.lits, List.mem_append] at h
    simp [GExpr.toExpr, Expr.hasBigLit, a.toExpr_noBig fn (fun n hn => h n (.inl hn)),
      b.toExpr_noBig fn (fun n hn => h n (.inr hn))]
  | .ite c t e, h => by
    simp only [GExpr.lits, List.mem_append] at h
    simp [GExpr.toExpr, Expr.hasBigLit, c.toExpr_noBig fn (fun n hn => h n (.inl (.inl hn))),
      t.toExpr_noBig fn (fun n hn => h n (.inl (.inr hn))), e.toExpr_noBig fn (fun n hn => h n (.inr hn))]
  | .call as, h => by
    simp only [GExpr.lits] at h
    simp [GExpr.toExpr, Expr.hasBigLit, as.toExprs_noBig fn h]

theorem GCond.toExpr_noBig (fn : String) :
    (c : GCond) → (∀ n ∈ c.lits, inInt64 n = true) → (c.toExpr fn).hasBigLit = false
  | .lt a b, h | .le a b, h | .eq a b, h => by
    simp only [GCond.lits, List.mem_append] at h
    simp [GCond.toExpr, Expr.hasBigLit, a.toExpr_noBig fn (fun n hn => h n (.inl hn)),
      b.toExpr_noBig fn (fun n hn => h n (.inr hn))]

theorem GArgs.toExprs_noBig (fn : String) :
    (as : GArgs) → (∀ n ∈ as.lits, inInt64 n = true) → Expr.hasBigLitList (as.toExprs fn) = false
  | .nil, _ => rfl
  | .cons a as, h => by
    simp only [GArgs.lits, List.mem_append] at h
    simp [GArgs.toExprs, Expr.hasBigLitList, a.toExpr_noBig fn (fun n hn => h n (.inl hn)),
      as.toExprs_noBig fn (fun n hn => h n (.inr hn))]
end

theorem GenFn.program_noBig (f : GenFn) (hl : f.LitsInRange) (xs : List Int) (hxs : ∀ x ∈ xs, inInt64 x = true) :
    Program.hasBigLit (f.program xs) = false := by
  simp [Program.hasBigLit, GenFn.program, GenFn.codegen, TopStmt.hasBigLit, MethodDef.hasBigLit, Expr.hasBigLit,
    Expr.hasBigLitList, f.body.toExpr_noBig _ hl, hasBigLitList_map_int _ hxs]

end SpinelSem.DSL
