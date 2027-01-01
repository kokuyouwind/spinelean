import SpinelSem.Eval

/-! # 同じ `proc { }` を2回動かして作った Proc の `==`（docs/decisions/2027-01-02-loop-proc-equality.md）

`while` の中などで、同じ場所を同じ環境で2回動かして作った Proc（`procTwin`）は、CRuby では等しい。 -/

namespace SpinelSem

/-- 同じ場所を同じ環境で2回動かして作った Proc どうしは等しい。 -/
theorem eqH_proc_twin {m : IntMode} {h : Heap} {a b n : Nat} (hs : structMembersH h "Proc" = none)
    (hm : cmpClassH h "Proc" = false) (ht : procTwin h a b = true) :
    eqH m h (n + 1) (.ref "Proc" a) (.ref "Proc" b) = .ok true := by
  simp [eqH, hs, hm, ht, Value.isStrRef, eqUnknownH]

/-- そうでない、番地の違う Proc は、写しを作っていなければ等しくない。 -/
theorem eqH_proc_ne {m : IntMode} {h : Heap} {a b n : Nat} (hs : structMembersH h "Proc" = none)
    (hm : cmpClassH h "Proc" = false) (hab : a ≠ b) (hc : procCopied h = false) (ht : procTwin h a b = false) :
    eqH m h (n + 1) (.ref "Proc" a) (.ref "Proc" b) = .ok false := by
  simp [eqH, hs, hm, hab, hc, ht, Value.isStrRef, eqUnknownH, objEq]

/-- Spinel のモードでは、印の変数をとらえない（だから、別に作った Proc は等しくない）。 -/
theorem procCaps_spinel {mode : IntMode} (hm : mode ≠ .cruby) (cs : List String) :
    ∀ x ∈ procCaps mode cs, isHere x = false := by
  intro x hx
  simpa [procCaps, hm, -isHere] using (List.mem_filter.mp hx).2

/-- 同じ場所（同じ名前 `k`）のセルが違えば、別の呼び出しで作った Proc なので、`procTwin` ではない。 -/
theorem procTwin_of_cells_ne {h : Heap} {a b c d : Nat} {l m : Bool} {ps qs : List String} {e f : Expr} {k : String}
    (ha : h[a]? = some (.proc l ps e [(k, .ref "%cell" c)])) (hb : h[b]? = some (.proc m qs f [(k, .ref "%cell" d)])) (hcd : c ≠ d) :
    procTwin h a b = false := by
  simp [procTwin, ha, hb, hcd]

end SpinelSem
