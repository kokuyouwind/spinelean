import SpinelSem.ArrayEqLemmas

/-!
# Hash#==（別の番地の Hash どうしを組で比べる）

docs/decisions/2026-12-03-hash-eq.md。意味論の `eqH` が、別の番地の Hash どうしを組ごとに比べるようになった
（CRuby の `rb_hash_equal`）。ここでは:

- `HashOk`: 意味論が Hash を Hash として扱えるヒープ（`Hash` という名前の Struct の印も、`Hash` への Comparable の include もない）
- `eqH_hash_plain`: 値がどれも `PlainV` の、別の番地の Hash どうしの `==` は、組の数が等しく、左辺のどの組も右辺で同じキーに
  同じ値が対応していること（`HashSame`）
- `binopM_hash_eq`・`binop_hash_eq`: Ruby の `a == b`（Hash どうし）の値（状態を変えない）
-/

namespace SpinelSem


/-- 意味論が Hash を Hash として扱えるヒープ: クラス名 `Hash` の Struct の印がなく、`Hash` に Comparable を include していない。 -/
def HashOk (h : Heap) : Prop := structMembersH h "Hash" = none ∧ cmpClassH h "Hash" = false

/-- 2つの Hash の組の列が `==` で等しい: 組の数が同じで、左辺のどの組についても、右辺で同じキーに同じ値が対応している
（キーの並び順は問わない。既定値は比べない）。キーは `eql?` で探す（`hashLookup`。-0.0 と 0.0 は同じキー）。 -/
def HashSame (es fs : List (Value × Value)) : Prop :=
  es.length = fs.length ∧ ∀ p ∈ es, hashLookup fs p.1 = some p.2

instance (es fs : List (Value × Value)) : Decidable (HashSame es fs) := by
  unfold HashSame; exact inferInstance

theorem lookup_mem_snd {fs : List (Value × Value)} {k w : Value} (h : fs.lookup k = some w) : ∃ p ∈ fs, p.2 = w := by
  induction fs with
  | nil => simp at h
  | cons p fs ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨(a, _), List.mem_cons_self, rfl⟩
    · obtain ⟨q, hq, hq2⟩ := ih h
      exact ⟨q, by simp [hq], hq2⟩

theorem hashLookup_mem_snd {fs : List (Value × Value)} {k w : Value} (h : hashLookup fs k = some w) : ∃ p ∈ fs, p.2 = w := by
  obtain ⟨q, hq, hq2⟩ := lookup_mem_snd h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  exact ⟨p, hp, hq2⟩

theorem allM_decide_ok {α : Type} {P : α → Prop} [DecidablePred P] :
    ∀ xs : List α, xs.allM (fun x => (Except.ok (decide (P x)) : Except Error Bool)) = .ok (decide (∀ x ∈ xs, P x))
  | [] => by simp [List.allM]; rfl
  | x :: xs => by
    by_cases hx : P x
    · simp only [List.allM, hx, decide_true]
      rw [allM_decide_ok xs]
      simp [hx]; rfl
    · simp [List.allM, hx]; rfl

/-- **別の番地の Hash どうしの `==`（値がどれも `PlainV`）**: 組の数が等しく、左辺のどの組も右辺で同じキーに同じ値が対応して
いるかどうか（`HashSame`）。キーは `eql?` で探す。両辺の Hash に NaN のキーがあると、同じ NaN のオブジェクトかどうかで
結果が変わるので、どちらかには NaN のキーがないこと（`hnan`。足した前提。主張の変更は docs/trust-boundary/statement-history.md）。
左辺のキーに Array・Set・Hash・Struct・Data と、`hash`・`eql?` を定義したクラスのオブジェクトがないこと（`hks`。足した前提。これらは中身で比べるので
`hashLookup` の同一性の比べ方と違う。docs/trust-boundary/changes/2026-12-20-array-keys.md・2026-12-24-value-object-keys.md）。 -/
theorem eqH_hash_plain (mode : IntMode) {h : Heap} (n : Nat) {a b : Nat} {es fs : List (Value × Value)} {d1 d2 : Value}
    {i1 i2 : Nat} (hok : HashOk h)
    (ha : hashGet h a = some (es, d1, i1)) (hb : hashGet h b = some (fs, d2, i2)) (hab : a ≠ b)
    (hes : ∀ p ∈ es, PlainV p.2) (hfs : ∀ p ∈ fs, PlainV p.2) (hnan : hasNaNKey es = false ∨ hasNaNKey fs = false)
    (hks : ∀ p ∈ es, formKey h p.1 = false) :
    eqH mode h (n + 2) (.ref "Hash" a) (.ref "Hash" b) = .ok (decide (HashSame es fs)) := by
  obtain ⟨hs, hc⟩ := hok
  have hu : eqUnknownH h (.ref "Hash" a) (.ref "Hash" b) = false := by simp [eqUnknownH, hc]
  rw [eqH.eq_def]
  simp only [hu, Bool.false_eq_true, ite_false, hs, hab, hashGetF, ha, hb]
  simp only [show ¬ ("Hash" = "Array" ∧ "Hash" = "Array") by decide, ite_false, and_self, ite_true]
  by_cases hl : es.length = fs.length
  · simp only [hl, ite_true]
    rw [allM_congr' (g := fun p => (Except.ok (decide (hashLookup fs p.1 = some p.2)) : Except Error Bool)) ?_]
    · rw [allM_decide_ok]
      simp [HashSame, hl]
    · intro p hp
      have hn : (isNaNKey p.1 && hasNaNKey fs) = false := by
        rcases hnan with h1 | h1
        · have : isNaNKey p.1 = false := by
            simp only [hasNaNKey, List.any_eq_false] at h1; simpa using h1 p hp
          simp [this]
        · simp [h1]
      have hr : hashLookupR h fs p.1 = .ok (hashLookup fs p.1) := by
        have := hks p hp
        simp only [formKey, Bool.or_eq_false_iff] at this
        simp [hashLookupR, this, -ownKey]
      simp only [hn, Bool.false_eq_true, ite_false, hr]
      cases hq : hashLookup fs p.1 with
      | some w2 =>
        obtain ⟨q, hq1, hq2⟩ := hashLookup_mem_snd hq
        have hw2 : PlainV w2 := hq2 ▸ hfs q hq1
        simp only
        rw [eqH_plain mode h n (hes p hp) hw2]
        by_cases he : p.2 = w2
        · subst he; simp
        · simp [he, Ne.symm he]
      | none => simp
  · simp [hl, HashSame]

/-- **Ruby の `a == b`（別の番地の Hash どうし、値がどれも `PlainV`）**: `HashSame` かどうかを返し、状態を変えない。 -/
theorem binopM_hash_eq (call : Callee) {c : Ctx} {st : St} {a b : Nat} {es fs : List (Value × Value)} {d1 d2 : Value}
    {i1 i2 : Nat} (hok : HashOk st.heap)
    (ha : hashGet st.heap a = some (es, d1, i1)) (hb : hashGet st.heap b = some (fs, d2, i2)) (hab : a ≠ b)
    (hes : ∀ p ∈ es, PlainV p.2) (hfs : ∀ p ∈ fs, PlainV p.2) (hnan : hasNaNKey es = false ∨ hasNaNKey fs = false)
    (hks : ∀ p ∈ es, formKey st.heap p.1 = false) :
    binopM call .eq (.ref "Hash" a) (.ref "Hash" b) c st = (.ok (.bool (decide (HashSame es fs))), st) := by
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet ha)).1
  obtain ⟨m, hm⟩ : ∃ m, st.heap.length + 1 = m + 2 := ⟨st.heap.length - 1, by omega⟩
  simp [binopM, binopD, BinOp.cmpName?, hok.2, binopO, liftE, hm, eqH_hash_plain c.mode m hok ha hb hab hes hfs hnan hks, Except.map]

/-- `binop .eq`（`a == b` を Comparable の呼び出しなしに書いたもの）でも同じ。 -/
theorem binop_hash_eq {c : Ctx} {st : St} {a b : Nat} {es fs : List (Value × Value)} {d1 d2 : Value} {i1 i2 : Nat}
    (hok : HashOk st.heap)
    (ha : hashGet st.heap a = some (es, d1, i1)) (hb : hashGet st.heap b = some (fs, d2, i2)) (hab : a ≠ b)
    (hes : ∀ p ∈ es, PlainV p.2) (hfs : ∀ p ∈ fs, PlainV p.2) (hnan : hasNaNKey es = false ∨ hasNaNKey fs = false)
    (hks : ∀ p ∈ es, formKey st.heap p.1 = false) :
    binop .eq (.ref "Hash" a) (.ref "Hash" b) c st = (.ok (.bool (decide (HashSame es fs))), st) := by
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet ha)).1
  obtain ⟨m, hm⟩ : ∃ m, st.heap.length + 1 = m + 2 := ⟨st.heap.length - 1, by omega⟩
  simp [binop, binopO, liftE, hm, eqH_hash_plain c.mode m hok ha hb hab hes hfs hnan hks, Except.map]

/-- 同じ番地の Hash は自分と等しい（`eqH` は番地が同じなら中身を見ない）。 -/
theorem eqH_hash_self (mode : IntMode) {h : Heap} (n : Nat) (a : Nat) (hok : HashOk h) :
    eqH mode h (n + 1) (.ref "Hash" a) (.ref "Hash" a) = .ok true := by
  obtain ⟨hs, hc⟩ := hok
  have hu : eqUnknownH h (.ref "Hash" a) (.ref "Hash" a) = false := by simp [eqUnknownH, hc]
  rw [eqH.eq_def]
  simp [hu, hs]

end SpinelSem
