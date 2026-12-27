import SpinelSem.ExceptionCauseLemmas
import SpinelSem.HeapLemmas
import SpinelSem.LogicLemmas

/-!
# `$!` と `cause` を使うメソッドの仕様の補題

docs/decisions/2026-12-22-exception-cause.md。`harness/ast.rb` は `$!` を、定数 `$!` に入れた要素が1つの配列に持つ。述語
`Errinfo h p g` は「ヒープ h で、その配列の番地が p、いまの `$!` が g」。読み書き（`dispatch_errinfo_get`・`dispatch_errinfo_set`）、元の値に戻すと
ヒープが元に戻ること（`Errinfo.set_self`）、`rescue` の節の選び方（`rescueSelect_std`・`rescueSelect_exception`）をまとめる。
例は `Specs/ExceptionCauseMessage.lean`。
-/

namespace SpinelSem

/-- `$!` を持つ配列（番地 p）の中身が g -/
def Errinfo (h : Heap) (p : Nat) (g : Value) : Prop := constGet h "$!" = some (.ref "Array" p) ∧ arrGet h p = some [g]

/-- 配列の中身を書き換えても、定数は変わらない。 -/
theorem constGet_set_arr {h : Heap} {p : Nat} {xs ys : List Value} (hp : arrGet h p = some xs) (x : String) :
    constGet (h.set p (.arr ys)) x = constGet h x := by
  induction h generalizing p with
  | nil => rfl
  | cons o t ih =>
    cases p with
    | zero =>
      cases o <;> simp_all [arrGet, constGet]
    | succ q =>
      have := ih (p := q) (by simpa [arrGet] using hp)
      cases o <;> simp [constGet, this]

/-- `$!` への代入のあとも、`$!` は同じ配列が持つ。 -/
theorem Errinfo.set {h : Heap} {p : Nat} {g : Value} (hE : Errinfo h p g) (g' : Value) : Errinfo (h.set p (.arr [g'])) p g' := by
  refine ⟨by rw [constGet_set_arr hE.2]; exact hE.1, ?_⟩
  have : p < h.length := by
    have := hE.2; unfold arrGet at this
    rcases Nat.lt_or_ge p h.length with hl | hl
    · exact hl
    · simp [List.getElem?_eq_none hl] at this
  simp [arrGet, this]

/-- `$!` を元の値に戻せば、ヒープは元のまま。 -/
theorem Errinfo.set_self {h : Heap} {p : Nat} {g : Value} (hE : Errinfo h p g) : h.set p (.arr [g]) = h := by
  have := hE.2; unfold arrGet at this
  split at this
  · next xs hx =>
    obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.1 hx
    simp at this; subst this; rw [← hx]; exact List.set_getElem_self hl
  · simp at this

variable {c : Ctx} {st : St}

/-- `$!` を読む。 -/
theorem dispatch_errinfo_get (call : Callee) {p : Nat} {g : Value} (h : arrGet st.heap p = some [g]) :
    dispatch call (.ref "Array" p) "[]" [.int 0] c st = (.ok g, st) := by
  rw [dispatch_array]; simp [arraySendO, h, arrIndex, normIndex]

/-- `$!` に代入する。 -/
theorem dispatch_errinfo_set (call : Callee) {p : Nat} {g : Value} (g' : Value) (h : arrGet st.heap p = some [g]) :
    dispatch call (.ref "Array" p) "[]=" [.int 0, g'] c st = (.ok g', { st with heap := st.heap.set p (.arr [g']) }) := by
  rw [dispatch_array, arr_set_run rfl h (zs := [g']) (by simp [arrSet, normIndex])]; rfl


/-- 組み込みのクラスの祖先は、ヒープによらない。 -/
theorem classAncestorsH_reserved (h : Heap) (cls d : String) (hr : (reservedClassNames.contains cls || isExcClass cls) = true)
    (hc : (classAncestors cls).contains d = true) : (classAncestorsH h cls).contains d = true := by
  have h' : ∀ n, (ancestorsH h n cls).contains d = true := by
    intro n; cases n with
    | zero => simpa [ancestorsH] using hc
    | succ n => simp only [ancestorsH, hr, ite_true]; exact hc
  exact h' h.length

/-- クラスを書かない `rescue` は、StandardError の下の組み込みの例外を捕まえる。 -/
theorem rescueSelect_std (h : Heap) (cls : String) (t : Option MTarget)
    (hr : (reservedClassNames.contains cls || isExcClass cls) = true := by decide)
    (hc : (classAncestors cls).contains "StandardError" = true := by decide) :
    rescueSelect h cls [{ classes := [], var := t }] = some (0, t) := by
  have := classAncestorsH_reserved h cls "StandardError" hr hc
  simp only [rescueSelect, RescueArm.catches, List.isEmpty_nil, ite_true, List.any_cons, this, Bool.true_or]

/-- `rescue Exception` は、組み込みの例外をどれも捕まえる（`$!` を戻すための隠れた節が使う）。 -/
theorem rescueSelect_exception (h : Heap) (cls : String) (ds : List String) (t : Option MTarget)
    (hr : (reservedClassNames.contains cls || isExcClass cls) = true := by decide)
    (hc : (classAncestors cls).contains "Exception" = true := by decide) :
    rescueSelect h cls [{ classes := "Exception" :: ds, var := t }] = some (0, t) := by
  have := classAncestorsH_reserved h cls "Exception" hr hc
  simp only [rescueSelect, RescueArm.catches, List.isEmpty_cons, Bool.false_eq_true, ite_false, ite_true, List.any_cons, this, Bool.true_or]

/-- `raise C, m` の例外を捕まえると、いまの `$!` を `cause` に持つ印がつく。 -/
theorem evalSend_catch_nil (mode : IntMode) (d m : String) (x : Value) :
    evalSend mode .nil "%exc" [.str "catch", .exc d m .nil, x] = .ok (.exc d m (excMark x true .nil)) :=
  evalSend_catch _ _ _ _ _ unmarked_nil
/-- `e.cause` は印の `cause`。 -/
theorem dispatch_excMark_cause (call : Callee) (d m : String) (g r : Value) (b : Bool) :
    dispatch call (.exc d m (excMark g b r)) "cause" [] c st = (.ok g, st) := by
  simp only [dispatch, dispatchO, primSendO, evalSend_excMark_cause, liftE, show runtimeName "cause" = false by decide, Bool.false_eq_true,
    reduceIte, String.reduceEq]
/-- `e.message`。 -/
theorem dispatch_exc_message (call : Callee) (d m : String) (r : Value) :
    dispatch call (.exc d m r) "message" [] c st = (.ok (.str m), st) := by
  have : evalSend c.mode (.exc d m r) "message" [] = .ok (.str m) := by simp [evalSend]
  simp only [dispatch, dispatchO, primSendO, this, liftE, show runtimeName "message" = false by decide, Bool.false_eq_true, reduceIte,
    String.reduceEq]

end SpinelSem
