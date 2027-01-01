import SpinelSem.Eval

/-! # 同じ `proc { }` を2回動かして作った Proc の `==`（docs/decisions/2027-01-02-loop-proc-equality.md）

`while` の中などで、同じ場所を同じ環境で2回動かして作った Proc（`procTwin`）は、CRuby では等しく、Spinel では等しくない。 -/

namespace SpinelSem

/-- CRuby では、同じ場所を同じ環境で2回動かして作った Proc どうしは等しい。 -/
theorem eqH_proc_twin_cruby {h : Heap} {a b n : Nat} (hs : structMembersH h "Proc" = none) (hm : cmpClassH h "Proc" = false)
    (ht : procTwin h a b = true) :
    eqH .cruby h (n + 1) (.ref "Proc" a) (.ref "Proc" b) = .ok true := by
  simp [eqH, hs, hm, ht, Value.isStrRef, eqUnknownH]

/-- Spinel では、番地の違う Proc は、写しを作っていなければ等しくない。 -/
theorem eqH_proc_ne_spinel {h : Heap} {a b n : Nat} (hs : structMembersH h "Proc" = none) (hm : cmpClassH h "Proc" = false)
    (hab : a ≠ b) (hc : procCopied h = false) :
    eqH .spinel h (n + 1) (.ref "Proc" a) (.ref "Proc" b) = .ok false := by
  simp [eqH, hs, hm, hab, hc, Value.isStrRef, eqUnknownH, objEq]

/-- 同じ場所（同じ名前 `k`）のセルが違えば、別の呼び出しで作った Proc なので、`procTwin` ではない。 -/
theorem procTwin_of_cells_ne {h : Heap} {a b c d : Nat} {l m : Bool} {ps qs : List String} {e f : Expr} {k : String}
    (ha : h[a]? = some (.proc l ps e [(k, .ref "%cell" c)])) (hb : h[b]? = some (.proc m qs f [(k, .ref "%cell" d)])) (hcd : c ≠ d) :
    procTwin h a b = false := by
  simp [procTwin, ha, hb, hcd]

end SpinelSem
