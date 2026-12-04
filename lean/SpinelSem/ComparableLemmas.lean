import SpinelSem.RubyMLemmas
import SpinelSem.HeapLemmas
import SpinelSem.ExcLemmas
import SpinelSem.LogicLemmas

/-!
# 段階43: include Comparable の仕様の証明の補題

docs/decisions/2026-12-02-module-comparable.md。`include Comparable` を書いたクラス `C` には、意味論が CRuby の compar.c と同じ手順の
メソッド（`cmpClampMethod C` など）を写す。ここでは、`C#<=>` が整数を返す（状態を変えない）なら、`clamp`・`between?` が
その符号で決まる値を返すことを示す。プログラムごとの `<=>` の仕様と組み合わせて使う（例: `Specs/MoneyClamp.lean`）。
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

variable {c : Ctx} {st : St}

/-- 整数どうしの `<=>` の値（-1・0・1）。 -/
def cmpI (x y : Int) : Int := if x < y then -1 else if x = y then 0 else 1

theorem cmpI_neg {x y : Int} : cmpI x y < 0 ↔ x < y := by unfold cmpI; by_cases h1 : x < y <;> by_cases h2 : x = y <;> simp [h1, h2] <;> omega
theorem cmpI_pos {x y : Int} : 0 < cmpI x y ↔ y < x := by unfold cmpI; by_cases h1 : x < y <;> by_cases h2 : x = y <;> simp [h1, h2] <;> omega
theorem cmpI_zero {x y : Int} : cmpI x y = 0 ↔ x = y := by unfold cmpI; by_cases h1 : x < y <;> by_cases h2 : x = y <;> simp [h1, h2] <;> omega

/-- Integer どうしの組み込みの `<=>`。 -/
theorem spaceship_int (m : IntMode) (x y : Int) : spaceship m (.int x) (.int y) = .ok (.int (cmpI x y)) := by
  simp only [spaceship, numCmp, evalBinOp_lt, evalBinOp_gt, evalBinOp_eq, cmpI]
  by_cases h1 : x < y <;> by_cases h2 : x = y <;> simp [h1, h2, Value.truthy, bind, Except.bind, pure, Except.pure]
  have h3 : y < x := by omega
  simp [h3]

/-- ユーザーのクラスのオブジェクトは nil ではない。 -/
theorem isAVH_ref_nil (h : Heap) (C : String) (a : Nat) (hC : (classAncestors C).contains "NilClass" = false) :
    isAVH h (.ref C a) "NilClass" = false := by
  rw [isAVH_reserved h _ (by decide)]; simpa [isAV, Value.className] using hC

/-- **`v.clamp(lo, hi)` の一般の仕様**（Comparable#clamp）: v・lo・hi はクラス C のオブジェクトで、`C#<=>` が lo・hi・v の組で
整数 `r1 = lo <=> hi`・`r2 = v <=> lo`・`r3 = v <=> hi` を返し状態を変えないなら、r1 が正なら ArgumentError、
そうでなければ r2 が 0 なら v、負なら lo、r3 が正なら hi、どれでもなければ v（状態は変えない）。 -/
theorem clamp_call {ms : Methods} {k : Nat} {C : String} {a b d : Nat} {r1 r2 r3 : Int}
    (hf : ms.find? (methodKey C "clamp") = some (cmpClampMethod C))
    (hC : (classAncestors C).contains "NilClass" = false)
    (hA : (C = "Array") = False) (hP : (C = "Proc") = False) (hH : (C = "Hash") = False)
    (h1 : ∀ st' : St, st'.heap = st.heap → st'.out = st.out →
      table ms k (methodKey C "<=>") [.ref C b, .ref C d] c st' = (.ok (.int r1), st'))
    (h2 : ∀ st' : St, st'.heap = st.heap → st'.out = st.out →
      table ms k (methodKey C "<=>") [.ref C a, .ref C b] c st' = (.ok (.int r2), st'))
    (h3 : ∀ st' : St, st'.heap = st.heap → st'.out = st.out →
      table ms k (methodKey C "<=>") [.ref C a, .ref C d] c st' = (.ok (.int r3), st')) :
    table ms (k + 1) (methodKey C "clamp") [.ref C a, .ref C b, .ref C d] c st =
      if 0 < r1 then (.error (.exc "ArgumentError" "min argument must be less than or equal to max argument"), st)
      else (.ok (if r2 = 0 then .ref C a else if r2 < 0 then .ref C b else if 0 < r3 then .ref C d else .ref C a), st) := by
  have hn : ∀ (h : Heap) (x : Nat), isAVH h (.ref C x) "NilClass" = false := fun h x => isAVH_ref_nil h C x hC
  have hi : ∀ (h : Heap) (n : Int), isAVH h (.int n) "NilClass" = false := fun _ _ => rfl
  have hdisp : ∀ (x : Nat) (vs : List Value) (st' : St),
      dispatch (table ms k) (.ref C x) "<=>" vs c st' = table ms k (methodKey C "<=>") (.ref C x :: vs) c st' :=
    fun x vs st' => dispatch_ref _ x hA hP (by simp) vs hH
  have hp : (cmpClampMethod C).body.hasProcRet = false := by
    simp [cmpClampMethod, cmpChkE, clampHiE, cmpIntE, cmpClassE, cmpReprE, outOfModelE, Expr.hasProcRet, Expr.hasProcRetList]
  rw [table_succ]
  simp only [invokeO, invokeDefO, hf, hp, withHomeO, catchRetO, ite_true, ite_false, Bool.false_eq_true]
  simp [rubym, denote, hi, hn, hdisp, h1, h2, h3, evalBinOp_lt, evalBinOp_eq, evalBinOp_gt, selfVal, evalSelf, liftE,
    List.lookup, Env.lookup, denoteArgs_cons, denoteArgs_nil, cmpClampMethod, cmpChkE, clampHiE, cmpIntE, isAM_run, andM_run,
    notM_run, Env.set, cmpA, cmpB, cmpVar, selfKey, raiseCM_str]
  by_cases q1 : 0 < r1 <;> by_cases q2 : r2 = 0 <;> by_cases q3 : r2 < 0 <;> by_cases q4 : 0 < r3 <;>
    simp [q1, q2, q3, q4]

/-- **`v.between?(lo, hi)` の一般の仕様**（Comparable#between?）: `C#<=>` が `r2 = v <=> lo`・`r3 = v <=> hi` の整数を返し
状態を変えないなら、r2 が負でも r3 が正でもないとき（lo ≤ v ≤ hi）だけ true（状態は変えない）。 -/
theorem between_call {ms : Methods} {k : Nat} {C : String} {a b d : Nat} {r2 r3 : Int}
    (hf : ms.find? (methodKey C "between?") = some (cmpBetweenMethod C))
    (hC : (classAncestors C).contains "NilClass" = false)
    (hA : (C = "Array") = False) (hP : (C = "Proc") = False) (hH : (C = "Hash") = False)
    (h2 : ∀ st' : St, st'.heap = st.heap → st'.out = st.out →
      table ms k (methodKey C "<=>") [.ref C a, .ref C b] c st' = (.ok (.int r2), st'))
    (h3 : ∀ st' : St, st'.heap = st.heap → st'.out = st.out →
      table ms k (methodKey C "<=>") [.ref C a, .ref C d] c st' = (.ok (.int r3), st')) :
    table ms (k + 1) (methodKey C "between?") [.ref C a, .ref C b, .ref C d] c st =
      (.ok (.bool (decide (0 ≤ r2 ∧ r3 ≤ 0))), st) := by
  have h1 : True := trivial
  have hn : ∀ (h : Heap) (x : Nat), isAVH h (.ref C x) "NilClass" = false := fun h x => isAVH_ref_nil h C x hC
  have hi : ∀ (h : Heap) (n : Int), isAVH h (.int n) "NilClass" = false := fun _ _ => rfl
  have hdisp : ∀ (x : Nat) (vs : List Value) (st' : St),
      dispatch (table ms k) (.ref C x) "<=>" vs c st' = table ms k (methodKey C "<=>") (.ref C x :: vs) c st' :=
    fun x vs st' => dispatch_ref _ x hA hP (by simp) vs hH
  have hp : (cmpBetweenMethod C).body.hasProcRet = false := by
    simp [cmpBetweenMethod, cmpChkE, clampHiE, cmpIntE, cmpClassE, cmpReprE, outOfModelE, Expr.hasProcRet, Expr.hasProcRetList]
  rw [table_succ]
  simp only [invokeO, invokeDefO, hf, hp, withHomeO, catchRetO, ite_true, ite_false, Bool.false_eq_true]
  simp [rubym, denote, hi, hn, hdisp, h1, h2, h3, evalBinOp_lt, evalBinOp_eq, evalBinOp_gt, selfVal, evalSelf, liftE,
    List.lookup, Env.lookup, denoteArgs_cons, denoteArgs_nil, cmpBetweenMethod, cmpChkE, clampHiE, cmpIntE, isAM_run, andM_run,
    notM_run, Env.set, cmpA, cmpB, cmpVar, selfKey, raiseCM_str]
  by_cases q2 : r2 < 0 <;> by_cases q3 : 0 < r3 <;> simp [q2, q3] <;> omega

end SpinelSem
