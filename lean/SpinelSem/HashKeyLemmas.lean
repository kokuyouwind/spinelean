import SpinelSem.HashLemmas

/-!
# Hash をキーにする Hash の補題

docs/decisions/2026-12-23-set-hash-rest.md。座標 `{x: i, y: j}` のような Hash をキーにした表（番地 `a`）を、
座標から値への対応 `m` として読む（`KeyMemo h a F m`）。

- `akeySnaps_append`・`akeySnaps_setHash`: キーにしたときの形の記録は、記録でないものをヒープに足しても、Hash を書き換えても変わらない
- `HashKeyed h b fk`: 番地 `b` の Hash はキーにしてから変わっていない（いまの形も記録も `fk`）
- `arrKeyMatch_keyed`・`arrKeyFind_memo`: 形 `F k` のキーを表から探すのは、`m` から `k` を探すのと同じ
- `hashArrKey_get`・`hashArrKey_set`: `h[k]` は `m` の値、`h[k] = v` は `memoSet m k v`（組み込みの `[]`・`store` としては
  `hashSendO_get_hash`・`hashSendO_store_hash`）
- `lookup_memoSet`・`lookup_memoSet_ne`: `memoSet` した対応は、入れたキーには入れた値、ほかのキーには前と同じ値
-/

namespace SpinelSem

/-! ## キーにしたときの形の記録 -/

theorem akeySnaps_append (h h' : Heap) (b : Nat) : akeySnaps (h ++ h') b = akeySnaps h b ++ akeySnaps h' b := by
  simp [akeySnaps]

@[simp] theorem akeySnaps_hash (es : List (Value × Value)) (d : Value) (n b : Nat) : akeySnaps [.hash es d n] b = [] := rfl

@[simp] theorem akeySnaps_snap (b c : Nat) (fm : List Value) :
    akeySnaps [akeySnapObj c fm] b = if c = b then [fm] else [] := by
  by_cases h : c = b <;> simp [akeySnaps, akeySnapObj, h]

/-- Hash を別の Hash に書き換えても、記録は変わらない。 -/
theorem akeySnaps_setHash {h : Heap} {a : Nat} {es es' : List (Value × Value)} {d d' : Value} {n n' : Nat}
    (ha : h[a]? = some (.hash es d n)) (b : Nat) : akeySnaps (h.set a (.hash es' d' n')) b = akeySnaps h b := by
  induction h generalizing a with
  | nil => simp at ha
  | cons o h ih =>
    cases a with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      rfl
    | succ a =>
      simp only [List.getElem?_cons_succ] at ha
      have := ih ha
      simp only [akeySnaps, List.set_cons_succ, List.filterMap_cons] at this ⊢
      rw [this]

/-! ## 平らな Hash（キーも値も `hashKeyOk`）の形 -/

/-- 平らな Hash の組の形。 -/
def flatForm (es : List (Value × Value)) : List Value := hashFormOf (es.map (fun p => ([p.1], [p.2])))

/-- 形になる平らな値（書き換えできる String などの参照を除く、`hashKeyOk` の値）。 -/
def FlatPairs (es : List (Value × Value)) : Prop :=
  ∀ p ∈ es, (hashKeyOk p.1 = true ∧ hashKeyOk p.2 = true)

theorem keyForm_flat (h : Heap) (fuel : Nat) {v : Value} (hv : hashKeyOk v = true) : keyForm h (fuel + 1) v = some [v] := by
  cases v <;> simp_all [keyForm, strDeref, hashKeyOk]

theorem keyForm_flatHash {h : Heap} {b : Nat} {es : List (Value × Value)} {d : Value} {n : Nat}
    (hb : h[b]? = some (.hash es d n)) (hf : FlatPairs es) (fuel : Nat) :
    keyForm h (fuel + 2) (.ref "Hash" b) = some (flatForm es) := by
  have : es.mapM (fun (p : Value × Value) => match keyForm h (fuel + 1) p.1, keyForm h (fuel + 1) p.2 with
      | some fk, some fv => some (fk, fv)
      | _, _ => none) = some (es.map (fun p => ([p.1], [p.2]))) := by
    clear hb
    induction es with
    | nil => rfl
    | cons p es ih =>
      have hp := hf p List.mem_cons_self
      have := ih (fun q hq => hf q (List.mem_cons_of_mem _ hq))
      simp only [List.mapM_cons, this, keyForm_flat h fuel hp.1, keyForm_flat h fuel hp.2]
      rfl
  simp only [keyForm, hashGetF, hashGet, hb, flatForm]
  exact congrArg (Option.map hashFormOf) this

/-! ## Hash をキーにした表を、対応として読む -/

/-- 番地 `b` の Hash は平らで、いまの形も、キーにしたときの形も `fk`。 -/
structure HashKeyed (h : Heap) (b : Nat) (fk : List Value) : Prop where
  get : ∃ es d n, h[b]? = some (.hash es d n) ∧ FlatPairs es ∧ flatForm es = fk
  snap : akeySnaps h b ≠ []
  same : ∀ s ∈ akeySnaps h b, s = fk

theorem HashKeyed.lt {h : Heap} {b : Nat} {fk : List Value} (hk : HashKeyed h b fk) : b < h.length := by
  obtain ⟨es, d, n, hb, _⟩ := hk.get
  exact (List.getElem?_eq_some_iff.mp hb).1

theorem HashKeyed.form {h : Heap} {b : Nat} {fk : List Value} (hk : HashKeyed h b fk) :
    keyForm h (h.length + 1) (.ref "Hash" b) = some fk := by
  obtain ⟨es, d, n, hb, hf, rfl⟩ := hk.get
  have := hk.lt
  obtain ⟨m, hm⟩ : ∃ m, h.length = m + 1 := ⟨h.length - 1, by omega⟩
  rw [hm]
  exact keyForm_flatHash hb hf m

/-- キーにした Hash は、形が同じなら等しく、違えば等しくない。 -/
theorem arrKeyMatch_keyed {h : Heap} {b : Nat} {fk fk' : List Value} (hk : HashKeyed h b fk) (hh : isHashForm fk' = true) :
    arrKeyMatch h fk' (.ref "Hash" b) = some (decide (fk = fk')) := by
  have hs := hk.snap
  have hall := hk.same
  by_cases e : fk = fk'
  · subst e
    simp [arrKeyMatch, hk.form, hs, hh]
    exact hall
  · simp [arrKeyMatch, hk.form, hh, e]

/-- `m` の `k` の値を `v` にする: あれば値だけを置き換え、なければ末尾に足す（Hash の挿入順と同じ）。 -/
def memoSet {κ : Type} [DecidableEq κ] (m : List (κ × Value)) (k : κ) (v : Value) : List (κ × Value) :=
  if (m.lookup k).isSome then m.map (fun p => if p.1 = k then (k, v) else p) else m ++ [(k, v)]

/-- 表の組 `p` が、対応の組 `q` を表す: キーは、形が `F q.1` の Hash。 -/
def KeyEntry {κ : Type} (h : Heap) (F : κ → List Value) (p : Value × Value) (q : κ × Value) : Prop :=
  ∃ b, p = (.ref "Hash" b, q.2) ∧ HashKeyed h b (F q.1)

/-- 表の組の列 `es` が、対応の組の列 `m` を順に表す。 -/
inductive KeyEntries {κ : Type} (h : Heap) (F : κ → List Value) : List (Value × Value) → List (κ × Value) → Prop where
  | nil : KeyEntries h F [] []
  | cons {p q es m} : KeyEntry h F p q → KeyEntries h F es m → KeyEntries h F (p :: es) (q :: m)

/-- 番地 `a` の Hash は、形が `F k` の Hash をキーにした表で、中身は `m`（同じキーは2つない）。まだない番地の形の記録はない。 -/
structure KeyMemo {κ : Type} (h : Heap) (a : Nat) (F : κ → List Value) (m : List (κ × Value)) : Prop where
  table : ∃ es, h[a]? = some (.hash es .nil 0) ∧ KeyEntries h F es m ∧ ∀ p ∈ es, p.1 ≠ .ref "Hash" a
  nodup : (m.map (·.1)).Nodup
  fresh : ∀ b, h.length ≤ b → akeySnaps h b = []

variable {κ : Type} [DecidableEq κ] {F : κ → List Value}

theorem arrKeyFind_memo {h : Heap} (hF : ∀ k, isHashForm (F k) = true) (hinj : ∀ i j, F i = F j → i = j) (k : κ)
    {es : List (Value × Value)} {m : List (κ × Value)} (hm : KeyEntries h F es m) :
    (m.lookup k = none ∧ arrKeyFind h (F k) es = some none) ∨
    ∃ b v, m.lookup k = some v ∧ arrKeyFind h (F k) es = some (some (.ref "Hash" b, v)) ∧ HashKeyed h b (F k) := by
  induction hm with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons p q es m hpq _ ih =>
    obtain ⟨b, rfl, hk⟩ := hpq
    obtain ⟨k', v⟩ := q
    simp only [arrKeyFind, arrKeyMatch_keyed hk (hF k)]
    by_cases e : k' = k
    · subst e
      exact .inr ⟨b, v, by simp, by simp, hk⟩
    · have h1 : F k' ≠ F k := fun h => e (hinj _ _ h)
      have h2 : (k == k') = false := by simp [Ne.symm e]
      simpa [h1, List.lookup, h2] using ih

theorem HashKeyed.frame {h h' : Heap} {b : Nat} {fk : List Value} (hk : HashKeyed h b fk) (hb : h'[b]? = h[b]?)
    (hs : akeySnaps h' b = akeySnaps h b) : HashKeyed h' b fk :=
  ⟨by rw [hb]; exact hk.get, by rw [hs]; exact hk.snap, by rw [hs]; exact hk.same⟩

omit [DecidableEq κ] in
theorem keyEntries_frame {h h' : Heap} {es : List (Value × Value)} {m : List (κ × Value)}
    (hm : KeyEntries h F es m)
    (hh : ∀ p ∈ es, ∀ b, p.1 = .ref "Hash" b → b < h.length → h'[b]? = h[b]? ∧ akeySnaps h' b = akeySnaps h b) :
    KeyEntries h' F es m := by
  induction hm with
  | nil => exact .nil
  | @cons p q es m hpq _ ih =>
    refine .cons ?_ (ih (fun p hp => hh p (List.mem_cons_of_mem _ hp)))
    obtain ⟨b, rfl, hk⟩ := hpq
    have := hh _ List.mem_cons_self b rfl hk.lt
    exact ⟨b, rfl, hk.frame this.1 this.2⟩

omit [DecidableEq κ] in
/-- 記録でないものをヒープの末尾に足しても、表は変わらない。 -/
theorem KeyMemo.append {h : Heap} {a : Nat} {m : List (κ × Value)} (hm : KeyMemo h a F m) (os : Heap)
    (ho : ∀ b, akeySnaps os b = []) : KeyMemo (h ++ os) a F m := by
  obtain ⟨es, ha, hes, hne⟩ := hm.table
  have hlt := (List.getElem?_eq_some_iff.mp ha).1
  refine ⟨⟨es, by rw [List.getElem?_append_left hlt, ha], keyEntries_frame hes ?_, hne⟩, hm.nodup, ?_⟩
  · intro p _ b _ hb
    exact ⟨List.getElem?_append_left hb, by simp [akeySnaps_append, ho]⟩
  · intro b hb
    simp only [List.length_append] at hb
    simp [akeySnaps_append, ho, hm.fresh b (by omega)]

/-- 見つけた組の値を置き換えるのは、対応の `k` の値を置き換えるのと同じ。 -/
theorem keyEntries_replace {h : Heap} (hF : ∀ k, isHashForm (F k) = true) (hinj : ∀ i j, F i = F j → i = j) {k : κ} {b : Nat}
    {v w : Value} (hb : HashKeyed h b (F k)) {es : List (Value × Value)} {m : List (κ × Value)}
    (hm : KeyEntries h F es m) (hn : (m.map (·.1)).Nodup)
    (hf : arrKeyFind h (F k) es = some (some (.ref "Hash" b, w)) ∨ ∀ q ∈ m, q.1 ≠ k) :
    KeyEntries h F (es.map (fun p => if p.1 = .ref "Hash" b then (p.1, v) else p))
      (m.map (fun q => if q.1 = k then (k, v) else q)) := by
  induction hm with
  | nil => exact .nil
  | @cons p q es m hpq _ ih =>
    obtain ⟨c, rfl, hk⟩ := hpq
    obtain ⟨k', u⟩ := q
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn ⊢
    simp only [arrKeyFind, arrKeyMatch_keyed hk (hF k)] at hf
    by_cases e : k' = k
    · subst e
      have hc : c = b := by
        rcases hf with hf | hf
        · simpa using congrArg (fun o => o.map (fun o => o.map (·.1))) hf
        · exact absurd rfl (hf (k', u) List.mem_cons_self)
      subst hc
      exact .cons ⟨c, by simp, by simpa using hk⟩ (ih hn.2 (.inr (fun q hq e => hn.1 q hq e)))
    · have hFk : F k' ≠ F k := fun h => e (hinj _ _ h)
      have hc : c ≠ b := by
        rintro rfl
        have := hk.form.symm.trans hb.form
        exact hFk (by simpa using this)
      refine .cons ⟨c, by simp [hc, e], by simpa [e] using hk⟩ (ih hn.2 ?_)
      rcases hf with hf | hf
      · exact .inl (by simpa [hFk] using hf)
      · exact .inr (fun q hq => hf q (List.mem_cons_of_mem _ hq))

theorem lookup_none_ne {m : List (κ × Value)} {k : κ} (h : m.lookup k = none) : ∀ q ∈ m, q.1 ≠ k := by
  intro q hq e
  simp only [List.lookup_eq_none_iff] at h
  simpa [e] using h q hq

omit [DecidableEq κ] in
theorem KeyEntries.snoc {h : Heap} {es : List (Value × Value)} {m : List (κ × Value)} {p : Value × Value} {q : κ × Value}
    (hm : KeyEntries h F es m) (hpq : KeyEntry h F p q) : KeyEntries h F (es ++ [p]) (m ++ [q]) := by
  induction hm with
  | nil => exact .cons hpq .nil
  | cons h _ ih => exact .cons h ih

omit [DecidableEq κ] in
/-- 記録のない番地の Hash は、まだ表のキーでない。 -/
theorem keyEntries_ne {h : Heap} {c : Nat} (hc : akeySnaps h c = []) {es : List (Value × Value)} {m : List (κ × Value)}
    (hm : KeyEntries h F es m) : ∀ p ∈ es, p.1 ≠ .ref "Hash" c := by
  induction hm with
  | nil => simp
  | @cons p q es m hpq _ ih =>
    obtain ⟨b, rfl, hk⟩ := hpq
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · intro e
      simp only [Value.ref.injEq, true_and] at e
      exact hk.snap (e ▸ hc)
    · exact ih p hp

/-- **`h[k]`**: 形が `F k` の Hash（番地 `c`）をキーに探すと、対応 `m` の `k` の値（なければ nil）。状態は変わらない。 -/
theorem hashArrKey_get {st : St} {a c : Nat} {m : List (κ × Value)} (hF : ∀ k, isHashForm (F k) = true)
    (hinj : ∀ i j, F i = F j → i = j) (hm : KeyMemo st.heap a F m) (k : κ)
    (hc : keyForm st.heap (st.heap.length + 1) (.ref "Hash" c) = some (F k)) :
    hashArrKeyO a (.ref "Hash" c) "[]" [] st = (.ok ((m.lookup k).getD .nil), st) := by
  obtain ⟨es, ha, hes, _⟩ := hm.table
  have hg : hashGet st.heap a = some (es, .nil, 0) := by simp [hashGet, ha]
  rcases arrKeyFind_memo hF hinj k hes with ⟨hl, hf⟩ | ⟨b, v, hl, hf, _⟩ <;> simp [hashArrKeyO, hg, hc, hf, hl]

/-- **`h[k] = v`**（`store`）: 形が `F k` の Hash（番地 `c`。まだキーにしていない）をキーに入れると、`memoSet m k v` の表になる。 -/
theorem hashArrKey_set {st : St} {a c : Nat} {m : List (κ × Value)} (hF : ∀ k, isHashForm (F k) = true)
    (hinj : ∀ i j, F i = F j → i = j) (hm : KeyMemo st.heap a F m) (k : κ) (v : Value) {fs : List (Value × Value)} {d : Value}
    {n : Nat} (hc : st.heap[c]? = some (.hash fs d n)) (hfl : FlatPairs fs) (hff : flatForm fs = F k)
    (hcs : akeySnaps st.heap c = []) (hca : c ≠ a) :
    ∃ h', hashArrKeyO a (.ref "Hash" c) "[]=" [v] st = (.ok v, { st with heap := h' }) ∧ KeyMemo h' a F (memoSet m k v) := by
  obtain ⟨es, ha, hes, hne⟩ := hm.table
  have hg : hashGet st.heap a = some (es, .nil, 0) := by simp [hashGet, ha]
  have hcl := (List.getElem?_eq_some_iff.mp hc).1
  have hal := (List.getElem?_eq_some_iff.mp ha).1
  have hform : keyForm st.heap (st.heap.length + 1) (.ref "Hash" c) = some (F k) := by
    obtain ⟨j, hj⟩ : ∃ j, st.heap.length = j + 1 := ⟨st.heap.length - 1, by omega⟩
    rw [hj, keyForm_flatHash hc hfl, hff]
  -- 表を書き換えても、キーの Hash とその記録は変わらない
  have hset : ∀ es', ∀ p ∈ es, ∀ b, p.1 = .ref "Hash" b → b < st.heap.length →
      (st.heap.set a (.hash es' .nil 0))[b]? = st.heap[b]? ∧
      akeySnaps (st.heap.set a (.hash es' .nil 0)) b = akeySnaps st.heap b := by
    intro es' p hp b hb _
    have : a ≠ b := by rintro rfl; exact hne p hp hb
    exact ⟨List.getElem?_set_ne this, akeySnaps_setHash ha b⟩
  rcases arrKeyFind_memo hF hinj k hes with ⟨hl, hf⟩ | ⟨b, w, hl, hf, hk⟩
  · have hnew := keyEntries_ne hcs hes
    have hany : es.any (fun p => p.1 = .ref "Hash" c) = false := by
      simp only [List.any_eq_false, decide_eq_true_eq]
      exact hnew
    refine ⟨(st.heap.set a (.hash (es ++ [(.ref "Hash" c, v)]) .nil 0)) ++ [akeySnapObj c (F k)], ?_, ?_⟩
    · simp [hashArrKeyO, hg, hform, hf, hany, St.setHeap]
    · have hal' : a < (st.heap.set a (.hash (es ++ [(.ref "Hash" c, v)]) .nil 0)).length := by simpa using hal
      refine ⟨⟨es ++ [(.ref "Hash" c, v)], ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [List.getElem?_append_left hal']
        simp [hal]
      · simp only [memoSet, hl, Option.isSome_none, Bool.false_eq_true, ite_false]
        refine KeyEntries.snoc (keyEntries_frame hes ?_) ⟨c, rfl, ⟨fs, d, n, ?_, hfl, hff⟩, ?_, ?_⟩
        · intro p hp b hb hlt
          have h1 := hset (es ++ [(.ref "Hash" c, v)]) p hp b hb hlt
          have h2 : c ≠ b := by rintro rfl; exact hnew p hp hb
          rw [List.getElem?_append_left (by simpa using hlt), akeySnaps_append]
          simp [h1.1, h1.2, h2]
        · rw [List.getElem?_append_left (by simpa using hcl), List.getElem?_set_ne (Ne.symm hca), hc]
        · simp [akeySnaps_append]
        · simp [akeySnaps_append, akeySnaps_setHash ha, hcs]
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hne p hp
        · simp only [List.mem_singleton] at hp
          subst hp
          simpa using hca
      · simp only [memoSet, hl, Option.isSome_none, Bool.false_eq_true, ite_false, List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨hm.nodup, by simp, ?_⟩
        intro x hx y hy e
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        simp only [List.mem_singleton] at hy
        exact lookup_none_ne hl q hq (e.trans hy)
      · intro b hb
        simp only [List.length_append, List.length_set, List.length_cons, List.length_nil] at hb
        have : c ≠ b := by omega
        simp [akeySnaps_append, akeySnaps_setHash ha, hm.fresh b (by omega), this]
  · refine ⟨st.heap.set a (.hash (es.map (fun p => if p.1 = .ref "Hash" b then (p.1, v) else p)) .nil 0), ?_, ?_⟩
    · simp [hashArrKeyO, hg, hform, hf, St.setHeap]
    · refine ⟨⟨_, by rw [List.getElem?_set_self hal], ?_, ?_⟩, ?_, ?_⟩
      · simp only [memoSet, hl, Option.isSome_some, ite_true]
        refine keyEntries_frame (keyEntries_replace hF hinj hk hes hm.nodup (.inl hf)) ?_
        intro p hp b' hb hlt
        obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
        exact hset _ p' hp' b' (by split at hb <;> simpa using hb) hlt
      · intro p hp
        obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
        have := hne p' hp'
        split <;> exact this
      · have : (m.map (fun p => if p.1 = k then (k, v) else p)).map (·.1) = m.map (·.1) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro q _
          by_cases e : q.1 = k <;> simp [e]
        simp only [memoSet, hl, Option.isSome_some, ite_true, this]
        exact hm.nodup
      · intro b' hb'
        rw [akeySnaps_setHash ha]
        exact hm.fresh b' (by simpa using hb')

instance instEnumBuiltinHashStore : EnumBuiltin "Hash" "store" false := ⟨by decide, by decide⟩

/-- 組み込みの `h[k]` に、形が `F k` の Hash を渡す。 -/
theorem hashSendO_get_hash {st : St} {a c : Nat} {m : List (κ × Value)} (hF : ∀ k, isHashForm (F k) = true)
    (hinj : ∀ i j, F i = F j → i = j) (hm : KeyMemo st.heap a F m) (k : κ)
    (hc : keyForm st.heap (st.heap.length + 1) (.ref "Hash" c) = some (F k)) :
    hashSendO a "[]" [.ref "Hash" c] st = (.ok ((m.lookup k).getD .nil), st) := by
  have hget := hashArrKey_get hF hinj hm k hc
  obtain ⟨es, ha, hes, _⟩ := hm.table
  have hg : hashGet st.heap a = some (es, .nil, 0) := by simp [hashGet, ha]
  have hin : hashKeyIn es (.ref "Hash" c) = false := rfl
  cases hes with
  | nil => simp [hashSendO, hg, hin, hashRefKeyO, hashMissO, hashMissKey]
  | cons hpq _ =>
    obtain ⟨b, rfl, _⟩ := hpq
    have hk : hashKeyLike (.ref "Hash" b) = false := rfl
    simpa [hashSendO, hg, hin, hashRefKeyO, hashMissO, hashMissKey, hk] using hget

/-- 組み込みの `h.store(k, v)` に、形が `F k` のまだキーにしていない Hash を渡す。 -/
theorem hashSendO_store_hash {st : St} {a c : Nat} {m : List (κ × Value)} (hF : ∀ k, isHashForm (F k) = true)
    (hinj : ∀ i j, F i = F j → i = j) (hm : KeyMemo st.heap a F m) (k : κ) (v : Value) {fs : List (Value × Value)} {d : Value}
    {n : Nat} (hc : st.heap[c]? = some (.hash fs d n)) (hfl : FlatPairs fs) (hff : flatForm fs = F k)
    (hcs : akeySnaps st.heap c = []) (hca : c ≠ a) :
    ∃ h', hashSendO a "store" [.ref "Hash" c, v] st = (.ok v, { st with heap := h' }) ∧ KeyMemo h' a F (memoSet m k v) := by
  obtain ⟨h', hset, hm'⟩ := hashArrKey_set hF hinj hm k v hc hfl hff hcs hca
  obtain ⟨es, ha, _⟩ := hm.table
  have hg : hashGet st.heap a = some (es, .nil, 0) := by simp [hashGet, ha]
  have hin : hashKeyIn es (.ref "Hash" c) = false := rfl
  refine ⟨h', ?_, hm'⟩
  simpa [hashSendO, hg, hashSendMore, strDeref, hin] using hset

/-- 入れたばかりのキーを引くと、入れた値。 -/
theorem lookup_memoSet (m : List (κ × Value)) (k : κ) (v : Value) : (memoSet m k v).lookup k = some v := by
  unfold memoSet
  split
  · rename_i h
    induction m with
    | nil => simp at h
    | cons p m ih =>
      obtain ⟨k', u⟩ := p
      by_cases e : k' = k
      · simp [e]
      · have h2 : (k == k') = false := by simp [Ne.symm e]
        simp only [List.lookup, h2] at h
        simpa [e, List.lookup, h2] using ih h
  · rename_i h
    simp only [Option.not_isSome_iff_eq_none] at h
    simp [List.lookup_append, h]

/-- ほかのキーの値は変わらない。 -/
theorem lookup_memoSet_ne (m : List (κ × Value)) {k k' : κ} (hk : k' ≠ k) (v : Value) :
    (memoSet m k v).lookup k' = m.lookup k' := by
  have h0 : (k' == k) = false := by simp [hk]
  have hmap : ∀ m : List (κ × Value), (m.map (fun p => if p.1 = k then (k, v) else p)).lookup k' = m.lookup k' := by
    intro m
    induction m with
    | nil => rfl
    | cons p m ih =>
      obtain ⟨j, u⟩ := p
      by_cases e : j = k
      · subst e
        simpa [List.lookup, h0] using ih
      · simp only [List.map_cons, e, ite_false, List.lookup, ih]
  unfold memoSet
  split
  · exact hmap m
  · simp [List.lookup_append, List.lookup, h0]

end SpinelSem
