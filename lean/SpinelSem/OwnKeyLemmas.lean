import SpinelSem.HashKeyLemmas

/-!
# `hash`・`eql?` を定義したクラスのオブジェクトをキーにする Hash の補題

docs/decisions/2026-12-24-value-object-keys.md。クラス `C` のオブジェクトをキーにした表（番地 `a`）を、キーの表す値から値への対応 `m` として
読む（`OwnMemo h a C O F m`。`O k` は `k` を表すオブジェクトの中身、`F k` はその `hash` の形）。

- `ownKeyFind_table`: 表から探すのは、対応から `k` を探すのと同じ。`eql?` は `hash` の形が同じキーにだけ呼ぶ
- `OwnMemo.get`・`OwnMemo.store`: `h[k]` は `m` の値、`h.store(k, v)` は `memoSet m k v`
-/

namespace SpinelSem

/-- 表の組: 番地 `t.1` にある、`t.2.1` を表すオブジェクトがキーで、値は `t.2.2`。 -/
def ownEntry {κ : Type} (C : String) (t : Nat × κ × Value) : Value × Value := (.ref C t.1, t.2.2)

/-- 番地 `a` の Hash は、クラス `C` のオブジェクトをキーにした表で、中身は `m`（同じキーは2つない）。どのキーも、中身は `O k`、
入れたときに覚えた `hash` の形は `F k`。まだない番地の形の記録はない。 -/
structure OwnMemo {κ : Type} (h : Heap) (a : Nat) (C : String) (O : κ → HeapObj) (F : κ → List Value) (m : List (κ × Value)) :
    Prop where
  table : ∃ T : List (Nat × κ × Value), h[a]? = some (.hash (T.map (ownEntry C)) .nil 0) ∧ T.map (·.2) = m ∧
    ∀ t ∈ T, h[t.1]? = some (O t.2.1) ∧ akeySnaps h t.1 ≠ [] ∧ ∀ s ∈ akeySnaps h t.1, s = F t.2.1
  nodup : (m.map (·.1)).Nodup
  fresh : ∀ b, h.length ≤ b → akeySnaps h b = []
  hash : definesH h C "hash" = true
  eql : definesH h C "eql?" = true
  plain : structMembersH h C = none

theorem structMembersH_append (h h' : Heap) (c : String) (hh : structMembersH h c = none) :
    structMembersH (h ++ h') c = structMembersH h' c := by
  induction h with
  | nil => rfl
  | cons o h ih => cases o <;> simp_all [structMembersH] <;> split at hh <;> simp_all

theorem structMembersH_setHash {h : Heap} {a : Nat} {es es' : List (Value × Value)} {d d' : Value} {n n' : Nat}
    (ha : h[a]? = some (.hash es d n)) (c : String) : structMembersH (h.set a (.hash es' d' n')) c = structMembersH h c := by
  induction h generalizing a with
  | nil => simp at ha
  | cons o h ih =>
    cases a with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha; rfl
    | succ a =>
      have := ih (a := a) (by simpa using ha)
      cases o <;> simp [structMembersH, this]

variable {κ : Type} [DecidableEq κ] {C : String} {O : κ → HeapObj} {F : κ → List Value}

theorem storedHash_own {h : Heap} {b : Nat} {fk : List Value} (hC : C ≠ "Set") (hd : definesH h C "hash" = true)
    (hs : akeySnaps h b ≠ []) (hall : ∀ s ∈ akeySnaps h b, s = fk) : storedHash h (.ref C b) = some fk := by
  cases hk : akeySnaps h b with
  | nil => exact absurd hk hs
  | cons s ss =>
    rw [hk] at hall
    obtain rfl := hall s List.mem_cons_self
    have : ss.all (fun t => decide (t = s)) = true := by
      simpa using fun t ht => hall t (List.mem_cons_of_mem _ ht)
    simp only [storedHash, hd, Bool.or_true, ite_true, hC, ite_false, hk, this]

/-- `hash` の形が `F k` のキー `.ref C c` を表から探すと、`k` の組が見つかる。形の違うキーには `eql?` を呼ばない。 -/
theorem ownKeyFind_table {inv : String → List Value → St → Outcome Value} {st : St} {c : Nat} {k : κ}
    (hinj : ∀ i j, F i = F j → i = j) (hop : ∀ k, hashOpaque (F k) = false) {T : List (Nat × κ × Value)}
    (hs : ∀ t ∈ T, storedHash st.heap (.ref C t.1) = some (F t.2.1))
    (he : ∀ t ∈ T, t.2.1 = k → ownEql inv st (.ref C c) (.ref C t.1) = .ok true) :
    ownKeyFind inv st (.ref C c) (F k) (T.map (ownEntry C)) = .ok ((T.find? (fun t => decide (t.2.1 = k))).map (ownEntry C)) := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    have ih := ih (fun t ht => hs t (List.mem_cons_of_mem _ ht)) (fun t ht => he t (List.mem_cons_of_mem _ ht))
    have h1 := hs t List.mem_cons_self
    simp only [List.map_cons, ownKeyFind, ownEntry, h1]
    by_cases e : t.2.1 = k
    · subst e
      have h2 := he t List.mem_cons_self rfl
      by_cases ec : (Value.ref C t.1) = .ref C c
      · simp [ec, ownEntry]
        simpa using ec
      · simp [ec, h2, ownEntry]
    · have hF : F t.2.1 ≠ F k := fun h => e (hinj _ _ h)
      have hf : List.find? (fun t => decide (t.2.1 = k)) (t :: T) = List.find? (fun t => decide (t.2.1 = k)) T := by simp [e]
      rw [hf]
      simpa only [hF, ite_false, hop, Bool.or_self, Bool.false_eq_true] using ih

theorem lookup_table (T : List (Nat × κ × Value)) (k : κ) :
    (T.map (·.2)).lookup k = (T.find? (fun t => decide (t.2.1 = k))).map (·.2.2) := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    by_cases e : t.2.1 = k
    · subst e; simp [List.lookup]
    · have h2 : (k == t.2.1) = false := by simp [Ne.symm e]
      simp [List.lookup, h2, e, ih]

/-- キーの形が `F k` で、中身が `O k` のキーには `eql?` が真になるオブジェクト `.ref C c`。 -/
structure OwnKeyed (inv : String → List Value → St → Outcome Value) (st : St) (C : String) (O : κ → HeapObj) (F : κ → List Value)
    (c : Nat) (k : κ) : Prop where
  form : hashFormO inv st (st.heap.length + 1) (.ref C c) = .ok (F k)
  eql : ∀ b, st.heap[b]? = some (O k) → ownEql inv st (.ref C c) (.ref C b) = .ok true

/-- **`h[k]`**: `k` を表すオブジェクトで引くと、対応 `m` の `k` の値（なければ nil）。状態は変わらない。 -/
theorem OwnMemo.get {inv : String → List Value → St → Outcome Value} {st : St} {a c : Nat} {m : List (κ × Value)} {k : κ}
    (hC : C ≠ "Set") (hinj : ∀ i j, F i = F j → i = j) (hop : ∀ k, hashOpaque (F k) = false)
    (hm : OwnMemo st.heap a C O F m) (hk : OwnKeyed inv st C O F c k) :
    hashOwnKeyO inv a "[]" [.ref C c] st = (.ok ((m.lookup k).getD .nil), st) := by
  obtain ⟨T, ha, rfl, hT⟩ := hm.table
  have hg : hashGet st.heap a = some (T.map (ownEntry C), .nil, 0) := by simp [hashGet, ha]
  have hf := ownKeyFind_table (inv := inv) (st := st) (c := c) (k := k) hinj hop
    (fun t ht => storedHash_own hC hm.hash (hT t ht).2.1 (hT t ht).2.2)
    (fun t ht e => hk.eql _ (e ▸ (hT t ht).1))
  have hn : ownKeyNames.contains "[]" = true := by decide
  simp only [hashOwnKeyO, hn, Bool.not_true, Bool.false_eq_true, ite_false, hg, hk.form, hf, ownKeyOpO, lookup_table, Option.map_map]
  rfl

/-- **`h.store(k, v)`**: `k` を表す、まだキーにしていないオブジェクト（番地 `c`）で入れると、`memoSet m k v` の表になる。 -/
theorem OwnMemo.store {inv : String → List Value → St → Outcome Value} {st : St} {a c : Nat} {m : List (κ × Value)} {k : κ}
    (v : Value) (hC : C ≠ "Set") (hinj : ∀ i j, F i = F j → i = j) (hop : ∀ k, hashOpaque (F k) = false)
    (hO : ∀ k es d n, O k ≠ .hash es d n) (hm : OwnMemo st.heap a C O F m) (hk : OwnKeyed inv st C O F c k)
    (hc : st.heap[c]? = some (O k)) (hcs : akeySnaps st.heap c = []) :
    ∃ h', hashOwnKeyO inv a "store" [.ref C c, v] st = (.ok v, { st with heap := h' }) ∧ OwnMemo h' a C O F (memoSet m k v) := by
  obtain ⟨T, ha, rfl, hT⟩ := hm.table
  have hg : hashGet st.heap a = some (T.map (ownEntry C), .nil, 0) := by simp [hashGet, ha]
  have hf := ownKeyFind_table (inv := inv) (st := st) (c := c) (k := k) hinj hop
    (fun t ht => storedHash_own hC hm.hash (hT t ht).2.1 (hT t ht).2.2)
    (fun t ht e => hk.eql _ (e ▸ (hT t ht).1))
  have hal := (List.getElem?_eq_some_iff.mp ha).1
  have hcl := (List.getElem?_eq_some_iff.mp hc).1
  have hne : ∀ b k', st.heap[b]? = some (O k') → a ≠ b := by
    rintro b k' hb rfl
    rw [ha] at hb
    exact hO k' _ _ _ (Option.some.inj hb).symm
  have hdef : ∀ es f, definesH (st.heap.set a (.hash es .nil 0)) C f = definesH st.heap C f := by
    intro es f
    have hset : ∀ (h : Heap) (a : Nat), h[a]? = some (.hash (T.map (ownEntry C)) .nil 0) →
        definesH (h.set a (.hash es .nil 0)) C f = definesH h C f := by
      intro h
      induction h with
      | nil => simp
      | cons o h ih =>
        intro a ha
        cases a with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha; rfl
        | succ a =>
          have := ih a (by simpa using ha)
          simp only [definesH, List.set_cons_succ, List.any_cons] at this ⊢
          rw [this]
    exact hset _ _ ha
  have hn : ownKeyNames.contains "store" = true := by decide
  have hlk := lookup_table T k
  cases hq : T.find? (fun t => decide (t.2.1 = k)) with
  | none =>
    rw [hq] at hf hlk
    have hnew : ∀ t ∈ T, t.2.1 ≠ k := by simpa using hq
    have hany : (T.map (ownEntry C)).any (fun p => p.1 = .ref C c) = false := by
      simp only [List.any_eq_false, List.mem_map, decide_eq_true_eq]
      rintro _ ⟨t, ht, rfl⟩ e
      simp only [ownEntry, Value.ref.injEq, true_and] at e
      exact (hT t ht).2.1 (e ▸ hcs)
    refine ⟨(st.heap.set a (.hash ((T ++ [(c, k, v)]).map (ownEntry C)) .nil 0)) ++ [akeySnapObj c (F k)], ?_, ?_⟩
    · simp only [hashOwnKeyO, hn, Bool.not_true, Bool.false_eq_true, ite_false, hg, hk.form, hf, ownKeyOpO, Option.map_none, hany]
      simp [St.setHeap, ownEntry]
    · have hlen : ∀ es, (st.heap.set a (.hash es .nil 0)).length = st.heap.length := by simp
      refine ⟨⟨T ++ [(c, k, v)], ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.getElem?_append_left (by simpa using hal), List.getElem?_set_self hal]
      · simp [memoSet, hlk]
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨h1, h2, h3⟩ := hT t ht
          have hcb : c ≠ t.1 := by rintro rfl; exact h2 hcs
          have hlt := (List.getElem?_eq_some_iff.mp h1).1
          rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_set_ne (hne _ _ h1), akeySnaps_append,
            akeySnaps_setHash ha]
          simpa [hcb] using ⟨h1, h2, h3⟩
        · simp only [List.mem_singleton] at ht
          subst ht
          rw [List.getElem?_append_left (by simpa using hcl), List.getElem?_set_ne (hne _ _ hc), akeySnaps_append,
            akeySnaps_setHash ha]
          simp [hc, hcs]
      · have hmem : ∀ q ∈ T.map (·.2), q.1 ≠ k := by
          rintro q hq'
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq'
          exact hnew t ht
        simp only [memoSet, hlk, Option.map_none, Option.isSome_none, Bool.false_eq_true, ite_false, List.map_append]
        refine List.nodup_append.mpr ⟨hm.nodup, by simp, ?_⟩
        intro x hx y hy e
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hx
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
        exact hmem q hq' (e.trans hy)
      · intro b hb
        simp only [List.length_append, hlen, List.length_cons, List.length_nil] at hb
        have : c ≠ b := by omega
        simp [akeySnaps_append, akeySnaps_setHash ha, hm.fresh b (by omega), this]
      · rw [definesH, List.any_append, ← definesH, hdef, hm.hash, Bool.true_or]
      · rw [definesH, List.any_append, ← definesH, hdef, hm.eql, Bool.true_or]
      · rw [structMembersH_append _ _ _ (by rw [structMembersH_setHash ha, hm.plain])]; rfl
  | some t0 =>
    rw [hq] at hf hlk
    have ht0 : t0 ∈ T := List.mem_of_find?_eq_some hq
    have hk0 : t0.2.1 = k := by simpa using List.find?_some hq
    let T' := T.map (fun t => if t.2.1 = k then (t.1, k, v) else t)
    -- 同じ番地のキーは、同じキー
    have hsame : ∀ t ∈ T, t.1 = t0.1 ↔ t.2.1 = k := by
      intro t ht
      constructor
      · intro e
        obtain ⟨-, h2, h3⟩ := hT t ht
        obtain ⟨-, -, h3'⟩ := hT t0 ht0
        obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ h2
        rw [← hk0]
        exact hinj _ _ ((h3 s hs).symm.trans (h3' s (e ▸ hs)))
      · intro e
        have hnd := hm.nodup
        have : ∀ (T : List (Nat × κ × Value)), ((T.map (·.2)).map (·.1)).Nodup → ∀ t ∈ T, ∀ t' ∈ T, t.2.1 = t'.2.1 → t = t' := by
          intro T
          induction T with
          | nil => simp
          | cons u T ih =>
            intro hnd t ht t' ht' e
            simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
            rcases List.mem_cons.mp ht with rfl | ht <;> rcases List.mem_cons.mp ht' with rfl | ht'
            · rfl
            · exact absurd e.symm (hnd.1 _ ⟨_, ht', rfl⟩)
            · exact absurd e (hnd.1 _ ⟨_, ht, rfl⟩)
            · exact ih hnd.2 t ht t' ht' e
        rw [this T hnd t ht t0 ht0 (e.trans hk0.symm)]
    have hrep : (T.map (ownEntry C)).map (fun p => if p.1 = (.ref C t0.1) then (p.1, v) else p) = T'.map (ownEntry C) := by
      simp only [T', List.map_map]
      apply List.map_congr_left
      intro t ht
      have := hsame t ht
      by_cases e : t.2.1 = k
      · simp [ownEntry, e, this.mpr e]
      · have : t.1 ≠ t0.1 := fun h => e (this.mp h)
        simp [ownEntry, e, this]
    refine ⟨st.heap.set a (.hash (T'.map (ownEntry C)) .nil 0), ?_, ?_⟩
    · simp only [hashOwnKeyO, hn, Bool.not_true, Bool.false_eq_true, ite_false, hg, hk.form, hf, ownKeyOpO, Option.map_some]
      simp only [ownEntry] at hrep ⊢
      rw [hrep]
      rfl
    · refine ⟨⟨T', List.getElem?_set_self hal, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [memoSet, hlk, Option.map_some, Option.isSome_some, ite_true, T', List.map_map]
        apply List.map_congr_left
        intro t _
        by_cases e : t.2.1 = k <;> simp [e]
      · intro t ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        obtain ⟨h1, h2, h3⟩ := hT u hu
        rw [akeySnaps_setHash ha]
        by_cases e : u.2.1 = k
        · simp only [e, ite_true]
          rw [List.getElem?_set_ne (hne _ _ h1)]
          exact ⟨e ▸ h1, h2, e ▸ h3⟩
        · simp only [e, ite_false]
          rw [List.getElem?_set_ne (hne _ _ h1)]
          exact ⟨h1, h2, h3⟩
      · have : ((T.map (·.2)).map (fun p => if p.1 = k then (k, v) else p)).map (·.1) = (T.map (·.2)).map (·.1) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro q _
          by_cases e : q.1 = k <;> simp [e]
        simp only [memoSet, hlk, Option.map_some, Option.isSome_some, ite_true, this]
        exact hm.nodup
      · intro b hb
        rw [akeySnaps_setHash ha]
        exact hm.fresh b (by simpa using hb)
      · rw [hdef, hm.hash]
      · rw [hdef, hm.eql]
      · rw [structMembersH_setHash ha, hm.plain]

omit [DecidableEq κ] in
/-- 記録でないものをヒープの末尾に足しても、表は変わらない。 -/
theorem OwnMemo.append {h : Heap} {a : Nat} {m : List (κ × Value)} (hm : OwnMemo h a C O F m) (os : Heap)
    (ho : ∀ b, akeySnaps os b = []) (hos : structMembersH os C = none) : OwnMemo (h ++ os) a C O F m := by
  obtain ⟨T, ha, hTm, hT⟩ := hm.table
  have hlt := (List.getElem?_eq_some_iff.mp ha).1
  refine ⟨⟨T, by rw [List.getElem?_append_left hlt, ha], hTm, ?_⟩, hm.nodup, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hT t ht
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1, akeySnaps_append, ho, List.append_nil]
    exact ⟨h1, h2, h3⟩
  · intro b hb
    simp only [List.length_append] at hb
    simp [akeySnaps_append, ho, hm.fresh b (by omega)]
  · rw [definesH, List.any_append, ← definesH, hm.hash, Bool.true_or]
  · rw [definesH, List.any_append, ← definesH, hm.eql, Bool.true_or]
  · rw [structMembersH_append _ _ _ hm.plain, hos]

/-- クラス `C` のオブジェクトをキーに渡す Hash のメソッドは `hashOwnKeyO`。 -/
theorem dispatch_ownKey (call : Callee) (a c : Nat) {f : String} (vs : List Value) {ctx : Ctx} {st : St}
    (hd : definesH st.heap C "hash" = true) (hC : C ∉ ["Array", "Hash", "Set", "String"]) [hf : EnumBuiltin "Hash" f false] :
    dispatch call (.ref "Hash" a) f (.ref C c :: vs) ctx st = hashOwnKeyO (fun g ws s => call g ws ctx s) a f (.ref C c :: vs) st := by
  have : ownKey st.heap (.ref C c) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hC
    unfold ownKey
    split <;> simp_all
  simp only [dispatch, dispatchO, hf.ok, ownKeyArg, this, ite_true, Bool.false_eq_true, ite_false, String.reduceEq]

end SpinelSem
