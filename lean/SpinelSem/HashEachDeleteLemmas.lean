import SpinelSem.HashLemmas

/-!
# Hash の `each` の途中で組が消える繰り返しの補題

docs/decisions/2026-12-17-hash-delete-during-each.md の意味論（`hashSkipW`）で、ブロックが Hash の組を消してよい
`h.each { |k, v| ... }` を、組ごとの不変条件で示す。

- `hashSkipW_mem`・`hashSkipW_not_mem`: いまの組が始めたときの組の部分列（`List.Sublist`）で、始めたときのキーが重ならなければ、
  `i` 回目は、始めたときの `i` 番目の組がまだ残っていればそれをブロックに渡し、消えていれば飛ばす
- `each_hash_del_inv`: 上を繰り返しにしたもの（`each_hash_inv` の、組が消えてよい版）
-/

namespace SpinelSem

/-- キーの重ならない組の並びで、キーの同じ2つの組は同じ。 -/
theorem eq_of_mem_of_fst_eq {es : List (Value × Value)} (hnd : (es.map Prod.fst).Nodup) :
    ∀ {x y : Value × Value}, x ∈ es → y ∈ es → x.1 = y.1 → x = y := by
  induction es with
  | nil => intro x y hx; simp at hx
  | cons e es ih =>
    intro x y hx hy hxy
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨hne, hnd⟩ := hnd
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd ⟨y, hy, hxy.symm⟩ hne
    · exact absurd ⟨x, hx, hxy⟩ hne
    · exact ih hnd hx hy hxy

/-- 組が消えずに残っていれば、`i` 回目は始めたときの `i` 番目の組をブロックに渡す。 -/
theorem hashSkipW_mem {es₀ es : List (Value × Value)} {a : Nat} {d : Value} {n : Nat} {b : Bool}
    {blk : List Value → St → Outcome Value} {i : Nat} {s : St}
    (hnd : (es₀.map Prod.fst).Nodup) (hi : i < es₀.length)
    (hg : hashGet s.heap a = some (es, d, n)) (hsub : es.Sublist es₀) (hm : es₀[i] ∈ es) :
    hashSkipW es₀ a b (hashEntryBlk blk a) [.int i] s = blk [es₀[i].1, es₀[i].2] s := by
  by_cases hl : es.length = es₀.length
  · have he : es = es₀ := hsub.eq_of_length hl
    subst he
    simp [hashSkipW, hashSkipArg, hg, hashEntryBlk, hashEntry?, List.getElem?_eq_getElem hi]
  · obtain ⟨j, hj, hjm⟩ : ∃ j, ∃ hj : j < es.length, es[j] = es₀[i] := List.getElem_of_mem hm
    have hf : es.findIdx? (fun p => decide (p.1 = es₀[i].1)) = some (es.findIdx (fun p => decide (p.1 = es₀[i].1))) := by
      rw [List.findIdx?_eq_some_iff_findIdx_eq]
      exact ⟨List.findIdx_lt_length_of_exists ⟨es₀[i], hm, by simp⟩, rfl⟩
    have hlt : es.findIdx (fun p => decide (p.1 = es₀[i].1)) < es.length :=
      List.findIdx_lt_length_of_exists ⟨es₀[i], hm, by simp⟩
    have hkey := List.findIdx_getElem (w := hlt)
    have heq : es[es.findIdx (fun p => decide (p.1 = es₀[i].1))] = es₀[i] := by
      apply eq_of_mem_of_fst_eq hnd (hsub.subset (List.getElem_mem hlt)) (List.getElem_mem hi)
      simpa using hkey
    simp [hashSkipW, hashSkipArg, hg, hl, List.getElem?_eq_getElem hi, hf, hashEntryBlk, hashEntry?,
      List.getElem?_eq_getElem hlt, heq]

/-- 組が消えていれば、`i` 回目は飛ばす（`each` なら何もしない）。 -/
theorem hashSkipW_not_mem {es₀ es : List (Value × Value)} {a : Nat} {d : Value} {n : Nat}
    {W : List Value → St → Outcome Value} {i : Nat} {s : St}
    (hnd : (es₀.map Prod.fst).Nodup) (hi : i < es₀.length)
    (hg : hashGet s.heap a = some (es, d, n)) (hsub : es.Sublist es₀) (hm : es₀[i] ∉ es) :
    hashSkipW es₀ a true W [.int i] s = (.ok .nil, s) := by
  have hl : es.length ≠ es₀.length := by
    intro hl; exact hm (by rw [hsub.eq_of_length hl]; exact List.getElem_mem hi)
  have hf : es.findIdx? (fun p => decide (p.1 = es₀[i].1)) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro x hx
    have : x ≠ es₀[i] := fun h => hm (h ▸ hx)
    simpa using fun h => this (eq_of_mem_of_fst_eq hnd (hsub.subset hx) (List.getElem_mem hi) h)
  simp [hashSkipW, hashSkipArg, hg, hl, List.getElem?_eq_getElem hi, hf]

/-- `h.each { |k, v| ... }` の繰り返しの不変条件（ブロックが組を消してよい版）。各回の前のいまの組 `es` は始めたときの組 `es₀` の
部分列で、`es₀` の `i` 番目の組が `es` に残っていればブロックが成功して `I (i + 1)` を保ち、消えていれば飛ばしても
`I (i + 1)` が成り立つなら、繰り返しは `I es₀.length` で終わる。 -/
theorem blockLoop_hash_del_inv {blk : List Value → St → Outcome Value} {a : Nat} {es₀ : List (Value × Value)} {d : Value}
    {m : Nat} (hnd : (es₀.map Prod.fst).Nodup)
    (I : Nat → St → Prop) (hh : ∀ i s, I i s → ∃ es, hashGet s.heap a = some (es, d, m) ∧ es.Sublist es₀)
    (hstep : ∀ i (hi : i < es₀.length) s es, I i s → hashGet s.heap a = some (es, d, m) → es₀[i] ∈ es →
      ∃ v s', blk [es₀[i].1, es₀[i].2] s = (.ok v, s') ∧ I (i + 1) s')
    (hskip : ∀ i (hi : i < es₀.length) s es, I i s → hashGet s.heap a = some (es, d, m) → es₀[i] ∉ es → I (i + 1) s) :
    ∀ n i s, es₀.length - i < n → i ≤ es₀.length → I i s →
      ∃ ws s', blockLoop (hashSkipW es₀ a true (hashEntryBlk blk a)) (timesNext es₀.length) i n s = (.ok ws, s') ∧
        I es₀.length s' := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    obtain ⟨es, hg, hsub⟩ := hh i s hI
    by_cases hlt : i < es₀.length
    · by_cases hm : es₀[i] ∈ es
      · obtain ⟨v, s1, h1, hI1⟩ := hstep i hlt s es hI hg hm
        obtain ⟨ws, s2, h2, hI2⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
        refine ⟨v :: ws, s2, ?_, hI2⟩
        simp [blockLoop, timesNext, hlt, hashSkipW_mem hnd hlt hg hsub hm, h1, h2]
      · obtain ⟨ws, s2, h2, hI2⟩ := ih (i + 1) s (by omega) (by omega) (hskip i hlt s es hI hg hm)
        refine ⟨.nil :: ws, s2, ?_, hI2⟩
        simp [blockLoop, timesNext, hlt, hashSkipW_not_mem hnd hlt hg hsub hm, h2]
    · have hi' : i = es₀.length := by omega
      subst hi'
      refine ⟨[], s, ?_, hI⟩
      simp [blockLoop, timesNext]

/-- `h.each { |k, v| ... }`（ブロックが組を消してよい版）: 始めたときの組 `es₀` のキーが重ならず、`each` の数を1つ増やした状態で
`I 0` が成り立ち、各回が `blockLoop_hash_del_inv` の条件を満たすなら、`h` を返し、最後の状態の `each` の数を1つ減らしたものが
結果の状態。 -/
theorem each_hash_del_inv {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Nat} {es₀ : List (Value × Value)}
    {d : Value} {m : Nat} {bound : Nat} {st : St} (hnd : (es₀.map Prod.fst).Nodup)
    (I : Nat → St → Prop) (h0 : hashGet st.heap a = some (es₀, d, m))
    (hh : ∀ i s, I i s → ∃ es, hashGet s.heap a = some (es, d, m + 1) ∧ es.Sublist es₀)
    (hstep : ∀ i (hi : i < es₀.length) s es, I i s → hashGet s.heap a = some (es, d, m + 1) → es₀[i] ∈ es →
      ∃ v s', blk [es₀[i].1, es₀[i].2] s = (.ok v, s') ∧ I (i + 1) s')
    (hskip : ∀ i (hi : i < es₀.length) s es, I i s → hashGet s.heap a = some (es, d, m + 1) → es₀[i] ∉ es → I (i + 1) s)
    (hbound : es₀.length < bound) (hI0 : I 0 (hashIterSet (· + 1) a st)) :
    ∃ s', blockSendO mode blk bound (.ref "Hash" a) "each" [] st = (.ok (.ref "Hash" a), hashIterSet (· - 1) a s') ∧
      I es₀.length s' := by
  obtain ⟨ws, s', h, hI⟩ := blockLoop_hash_del_inv hnd I hh hstep hskip bound 0 _ (by omega) (by omega) hI0
  refine ⟨s', ?_, hI⟩
  simp [blockSendO, hashEachO, hashIterO, h0, h]

end SpinelSem
