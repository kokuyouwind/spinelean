import SpinelSem.EvalEqns

/-!
# クラスの値と equal?

docs/decisions/2026-12-22-class-values.md。`harness/ast.rb` は `x.class` を `nil.%conv("%class", x)`、`x.equal?(y)` を
`nil.%conv("%same", x, y)` に読む。

- `dispatchO_class_int`・`dispatchO_class_str`・`dispatchO_class_nil`・`dispatchO_class_ary`・`dispatchO_class_user`: `x.class` の値
- `sameObj_eq`: `equal?` が真なら、意味論の値も等しい
- `sameObj_ref`: ヒープのオブジェクトは自分自身と `equal?`
- `dispatchO_same_ref`・`dispatchO_same_ne`: `equal?` の値（同じ番地なら真、書き換えできるオブジェクトの番地が違えば偽）
- `dispatchO_class_new`: クラスの値の `new` は、そのクラスの initialize を呼ぶ
- `classCaseEq_class`: `x.class === x` はいつも真
-/

namespace SpinelSem

variable (mode : IntMode) (inv : String → List Value → St → Outcome Value) (st : St)

theorem dispatchO_class {v : Value} {c : String} (h : valueClass? st.heap v = some c) :
    dispatchO mode inv .nil "%conv" [.str "%class", v] st = (.ok (classVal c), st) := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO, h]

theorem dispatchO_class_int (n : Int) :
    dispatchO mode inv .nil "%conv" [.str "%class", .int n] st = (.ok (classVal "Integer"), st) :=
  dispatchO_class mode inv st rfl

theorem dispatchO_class_str (s : String) :
    dispatchO mode inv .nil "%conv" [.str "%class", .str s] st = (.ok (classVal "String"), st) :=
  dispatchO_class mode inv st rfl

theorem dispatchO_class_nil : dispatchO mode inv .nil "%conv" [.str "%class", .nil] st = (.ok (classVal "NilClass"), st) :=
  dispatchO_class mode inv st rfl

theorem dispatchO_class_ary (a : Nat) :
    dispatchO mode inv .nil "%conv" [.str "%class", .ref "Array" a] st = (.ok (classVal "Array"), st) :=
  dispatchO_class mode inv st (by simp [valueClass?, valueClass?.plain])

/-- ユーザーのクラスのオブジェクトの `class` はそのクラス。 -/
theorem dispatchO_class_user {c : String} (a : Nat) (h : userObjClass st.heap c = true) :
    dispatchO mode inv .nil "%conv" [.str "%class", .ref c a] st = (.ok (classVal c), st) := by
  refine dispatchO_class mode inv st ?_
  have hc : c ≠ "Enumerator" := by rintro rfl; simp [userObjClass, builtinClassNames] at h
  simp [valueClass?, valueClass?.plain, hc, h]

/-- **`equal?` が真なら、2つの値は意味論でも同じ値。** -/
theorem sameObj_eq {v w : Value} (h : sameObj? v w = some true) : v = w := by
  unfold sameObj? at h
  split at h
  · split at h
    · assumption
    · split at h <;> simp at h
  · split at h <;> simp at h
  · split at h <;> simp at h
  · split at h <;> simp at h
  · split at h
    · simp at h
    · rename_i hne; exact Decidable.not_not.1 hne

theorem sameObj_ref (c : String) (a : Nat) : sameObj? (.ref c a) (.ref c a) = some true := by simp [sameObj?]

/-- 中身を書き換えられるクラスのオブジェクトは、番地が違えば別のオブジェクト。 -/
theorem sameObj_ne {c : String} {a b : Nat} (hc : sameObj?.identRef c = true) (h : a ≠ b) :
    sameObj? (.ref c a) (.ref c b) = some false := by simp [sameObj?, h, hc]

theorem dispatchO_same {v w : Value} {b : Bool} (h : sameObj? v w = some b) :
    dispatchO mode inv .nil "%conv" [.str "%same", v, w] st = (.ok (.bool b), st) := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO, h]

theorem dispatchO_same_ref (c : String) (a : Nat) :
    dispatchO mode inv .nil "%conv" [.str "%same", .ref c a, .ref c a] st = (.ok (.bool true), st) :=
  dispatchO_same mode inv st (sameObj_ref c a)

theorem dispatchO_same_ne {c : String} {a b : Nat} (hc : sameObj?.identRef c = true) (h : a ≠ b) :
    dispatchO mode inv .nil "%conv" [.str "%same", .ref c a, .ref c b] st = (.ok (.bool false), st) :=
  dispatchO_same mode inv st (sameObj_ne hc h)

/-- **`x.class === x` は真**（`x.class` が意味論にある値なら）。 -/
theorem classCaseEq_class {h : Heap} {v : Value} {c : String} (hc : valueClass? h v = some c) : classCaseEq h c v = true := by
  simp [classCaseEq, hc]

/-! ## クラスの値の `new`（docs/decisions/2026-12-23-class-hooks.md） -/

/-- このファイルで定義した、例外クラスでないクラスの名前か（値の `new` が、そのクラスの initialize を呼ぶもの）。 -/
def newableClass (h : Heap) (c : String) : Bool :=
  !(reservedClassNames.contains c || (classAncestorsH h c).contains "Exception" || c.toList.contains ':' ||
    ["Regexp", "MatchData", "Encoding"].contains c)

/-- クラスの値 `k` の `k.new(...)` は、`C.new(...)` と同じく C の initialize を呼ぶ。 -/
theorem dispatchO_class_new {c : String} (h : newableClass st.heap c = true) (args : List Value) :
    dispatchO mode inv .nil "%conv" (.str "%class_new" :: classVal c :: args) st = inv (ctorName c) (.obj c [] :: args) st := by
  have hk : classValOf? (classVal c) = some c := rfl
  have hu : classNewUser? st.heap (.str "%class_new" :: classVal c :: args) = some (c, args) := by
    simp only [newableClass, Bool.not_eq_true'] at h
    simp only [classNewUser?, hk, h, Bool.false_eq_true, ite_false]
  have ht : convToARecv (.str "%class_new" :: classVal c :: args) = none := by
    unfold convToARecv; split <;> simp_all
  have hc : convKind "%class_new" = none := rfl
  simp only [dispatchO, convO, hc, ht, hu]
  simp

end SpinelSem
