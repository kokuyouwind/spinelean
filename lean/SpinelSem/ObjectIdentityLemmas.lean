import SpinelSem.ArgvLemmas

/-! # 凍結した String の表と、入れ子の `==`（docs/decisions/2026-12-27-object-identity.md）

CRuby と Spinel は、中身の同じ凍結した String を1つにする。意味論は、その表の行をヒープに置く（`internO`）。表がおかしくなっていなければ
（`FstrOk`。空のヒープから始めれば成り立つ）、`nil.%conv("%fstr", "s")` は中身 `s` の凍結した String を返し、もう一度呼ぶと同じものを返す。 -/

namespace SpinelSem

variable {inv : String → List Value → St → Outcome Value} {st : St} {s : String}

/-- 凍結した String の表のどの行も、その中身の凍結した String を指している。 -/
def FstrOk (h : Heap) : Prop :=
  ∀ s v, identRow (fstrKey s) h = some v → ∃ a, v = .ref "String" a ∧ h[a]? = some (.frozen (.strBuf s) true)

theorem FstrOk.nil : FstrOk [] := fun _ _ h => by simp [identRow] at h

theorem fstrKey_inj {s t : String} (h : fstrKey s = fstrKey t) : s = t := by
  have := congrArg String.toList h
  simp only [fstrKey, String.toList_append] at this
  exact String.toList_inj.mp (List.append_cancel_left this)

theorem identRow_append (k : String) (h t : Heap) : identRow k (h ++ t) = (identRow k h).or (identRow k t) := by
  induction h with
  | nil => rfl
  | cons o h ih =>
    cases o <;> simp only [List.cons_append, identRow, ih]
    split <;> rfl

/-- `internO` は、中身 `s` の凍結した String を返す。変えるのはヒープの後ろに足すことだけで、表は正しいまま。環境などには関係しない。 -/
theorem internO_ok (s : String) {h : Heap} (hw : FstrOk h) :
    ∃ a new, (∀ st : St, st.heap = h → internO s st = (.ok (.ref "String" a), { st with heap := h ++ new })) ∧
      (h ++ new)[a]? = some (.frozen (.strBuf s) true) ∧ identRow (fstrKey s) (h ++ new) = some (.ref "String" a) ∧ FstrOk (h ++ new) := by
  cases hr : identRow (fstrKey s) h with
  | some v =>
    obtain ⟨a, rfl, ha⟩ := hw s v hr
    exact ⟨a, [], fun st hs => by subst hs; simp [internO, cachedO, hr], by simpa using ha, by simpa using hr, by simpa using hw⟩
  | none =>
    refine ⟨h.length, [.frozen (.strBuf s) true, .const (fstrKey s) (.ref "String" h.length)],
      fun st hs => by subst hs; simp [internO, cachedO, frozenRowO, hr], by simp, by simp [identRow_append, hr, identRow], ?_⟩
    intro t v ht
    rw [identRow_append] at ht
    cases hh : identRow (fstrKey t) h with
    | some w =>
      obtain ⟨a, hv, ha⟩ := hw t w hh
      simp only [hh, Option.some_or, Option.some.injEq] at ht
      subst ht
      exact ⟨a, hv, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]; exact ha⟩
    | none =>
      simp only [hh, Option.none_or, identRow] at ht
      split at ht
      · rename_i hk
        obtain rfl := fstrKey_inj hk
        exact ⟨h.length, by simpa using ht.symm, by simp⟩
      · simp at ht

/-- **同じ中身の凍結した String は、同じオブジェクト**: 一度表に入った中身では、`internO` は状態を変えずに同じ番地を返す。 -/
theorem internO_again {v : Value} (hr : identRow (fstrKey s) st.heap = some v) : internO s st = (.ok v, st) := by
  simp [internO, cachedO, hr]

/-- `nil.%conv("%fstr", "s")`（`"s".freeze` と、凍結したリテラル）。 -/
theorem conv_fstr (mode : IntMode) : dispatchO mode inv .nil "%conv" [.str "%fstr", .str s] st = internO s st := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, classNewUser?, nilConvO, nilEnumrConvO, nilClassConvO, nilIdentO]

/-- `equal?` を書くプログラムのリテラルは、CRuby モードでは書き換えできる新しい String。 -/
theorem conv_lit_cruby : dispatchO .cruby inv .nil "%conv" [.str "%lit", .str s] st =
    (.ok (.ref "String" st.heap.length), { st with heap := st.heap ++ [.strBuf s] }) := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, classNewUser?, nilConvO, nilEnumrConvO, nilClassConvO, nilIdentO, allocO]

/-- Spinel モードでは、表の String。 -/
theorem conv_lit_spinel : dispatchO .spinel inv .nil "%conv" [.str "%lit", .str s] st = internO s st := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, classNewUser?, nilConvO, nilEnumrConvO, nilClassConvO, nilIdentO]

/-- 組み込みのメソッドの値を、性質の決まった String にする変換。 -/
theorem conv_made (mode : IntMode) (g : String) (x v : Value) :
    dispatchO mode inv .nil "%conv" [.str "%made", .str g, x, v] st = madeO mode g x v st := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, classNewUser?, nilConvO, nilEnumrConvO, nilClassConvO, nilIdentO]

/-- 凍結した String の `frozen?`。 -/
theorem conv_frozen_fstr (mode : IntMode) {a : Nat} (ha : st.heap[a]? = some (.frozen (.strBuf s) true)) :
    dispatchO mode inv .nil "%conv" [.str "%frozen?", .ref "String" a] st = (.ok (.bool true), st) := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, classNewUser?, nilConvO, frozenQO, ha]

/-- 入れ子の中のオブジェクトの `==` も呼ぶ `v == w`。 -/
theorem conv_nest_eq (mode : IntMode) (v w : Value) :
    dispatchO mode inv .nil "%conv" [.str "%nest_eq", v, w] st = nestEqO mode inv (st.heap.length + 1) v w st := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, classNewUser?, nestConvO]

end SpinelSem
