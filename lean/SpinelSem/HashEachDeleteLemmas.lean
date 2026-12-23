import SpinelSem.LogicLemmas

/-!
# Hash の `each` の途中で組が消える繰り返しの補題

docs/decisions/2026-12-17-hash-delete-during-each.md の意味論（`hashSkipW`）で、ブロックが Hash の組を消してよい
`h.each { |k, v| ... }` を、組ごとの不変条件で示す。ブロックが既にあるキーの値を書き換える（`h[k] = v`）のも同じ形で扱う。

- `hashSkipW_key_mem_entry`（`W` はどの形でもよい）・`hashSkipW_key_mem`・`hashSkipW_key_not_mem`: いまの組のキーの並びが始めたときのキーの並びの部分列（`List.Sublist`）で、
  始めたときのキーが重ならなければ、`i` 回目は、始めたときの `i` 番目のキーがまだ残っていればそのキーといまの値をブロックに渡し、
  消えていれば飛ばす（ブロックが組を消しても、値を書き換えてもよい）
- `each_hash_key_inv`: 上を繰り返しにしたもの（`each_hash_inv` の、組が消え、値が変わってよい版）
- `each_hash_del_inv`: 組が消えるだけの版（値は変わらない。`each_hash_key_inv` の系）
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

/-- キーの並びが始めたときのキーの並びの部分列なら、組の数が同じときはキーの並びも同じ。 -/
theorem keys_eq_of_length {es₀ es : List (Value × Value)} (hsub : (es.map Prod.fst).Sublist (es₀.map Prod.fst))
    (hl : es.length = es₀.length) : es.map Prod.fst = es₀.map Prod.fst :=
  hsub.eq_of_length (by simpa using hl)

/-- キーがまだ残っていれば、`i` 回目は、いまの組でそのキーの位置 `j` を `W` に渡す（`hashEntry?` で読むと、始めたときの
`i` 番目の組のキー `es₀[i].1` のいまの組 `e`）。`W` はどの形でもよい（`each` の `hashEntryBlk`、Enumerable の本体の `hashAssocBlk`）。 -/
theorem hashSkipW_key_mem_entry {es₀ es : List (Value × Value)} {a : Nat} {d : Value} {n : Nat}
    {W : List Value → St → Outcome Value} {i : Nat} {s : St} {e : Value × Value}
    (hnd : (es₀.map Prod.fst).Nodup) (hi : i < es₀.length)
    (hg : hashGet s.heap a = some (es, d, n)) (hsub : (es.map Prod.fst).Sublist (es₀.map Prod.fst))
    (he : e ∈ es) (hk : e.1 = es₀[i].1) :
    ∃ j : Nat, hashSkipW es₀ a W [.int i] s = W [.int j] s ∧ hashEntry? a [.int j] s = some e := by
  have hnde : (es.map Prod.fst).Nodup := hnd.sublist hsub
  by_cases hl : es.length = es₀.length
  · have hm := keys_eq_of_length hsub hl
    have hi' : i < es.length := by omega
    have hki : es[i].1 = es₀[i].1 := by
      have := congrArg (·[i]?) hm
      simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using this
    have hei : es[i] = e := eq_of_mem_of_fst_eq hnde (List.getElem_mem hi') he (by rw [hki, hk])
    exact ⟨i, by simp [hashSkipW, hashSkipArg, hg, hl], by simp [hashEntry?, hg, List.getElem?_eq_getElem hi', hei]⟩
  · have hex : ∃ x ∈ es, decide (x.1 = es₀[i].1) = true := ⟨e, he, by simp [hk]⟩
    have hf : es.findIdx? (fun p => decide (p.1 = es₀[i].1)) = some (es.findIdx (fun p => decide (p.1 = es₀[i].1))) := by
      rw [List.findIdx?_eq_some_iff_findIdx_eq]
      exact ⟨List.findIdx_lt_length_of_exists hex, rfl⟩
    have hlt : es.findIdx (fun p => decide (p.1 = es₀[i].1)) < es.length := List.findIdx_lt_length_of_exists hex
    have hkey := List.findIdx_getElem (w := hlt)
    have heq : es[es.findIdx (fun p => decide (p.1 = es₀[i].1))] = e := by
      apply eq_of_mem_of_fst_eq hnde (List.getElem_mem hlt) he
      rw [hk]; simpa using hkey
    exact ⟨es.findIdx (fun p => decide (p.1 = es₀[i].1)),
      by simp [hashSkipW, hashSkipArg, hg, hl, List.getElem?_eq_getElem hi, hf],
      by simp [hashEntry?, hg, List.getElem?_eq_getElem hlt, heq]⟩

/-- キーがまだ残っていれば、`i` 回目は、始めたときの `i` 番目の組のキー `es₀[i].1` と、そのキーのいまの値をブロックに渡す
（呼ばれる側が値を書き換えていれば、書き換えた後の値）。 -/
theorem hashSkipW_key_mem {es₀ es : List (Value × Value)} {a : Nat} {d : Value} {n : Nat}
    {blk : List Value → St → Outcome Value} {i : Nat} {s : St} {e : Value × Value}
    (hnd : (es₀.map Prod.fst).Nodup) (hi : i < es₀.length)
    (hg : hashGet s.heap a = some (es, d, n)) (hsub : (es.map Prod.fst).Sublist (es₀.map Prod.fst))
    (he : e ∈ es) (hk : e.1 = es₀[i].1) :
    hashSkipW es₀ a (hashEntryBlk blk a) [.int i] s = blk [e.1, e.2] s := by
  obtain ⟨j, h1, h2⟩ := hashSkipW_key_mem_entry (W := hashEntryBlk blk a) hnd hi hg hsub he hk
  rw [h1]; simp [hashEntryBlk, h2]

/-- キーが消えていれば、`i` 回目は飛ばす（`each` なら何もしない）。 -/
theorem hashSkipW_key_not_mem {es₀ es : List (Value × Value)} {a : Nat} {d : Value} {n : Nat}
    {W : List Value → St → Outcome Value} {i : Nat} {s : St}
    (hi : i < es₀.length)
    (hg : hashGet s.heap a = some (es, d, n)) (hsub : (es.map Prod.fst).Sublist (es₀.map Prod.fst))
    (hm : es₀[i].1 ∉ es.map Prod.fst) :
    hashSkipW es₀ a W [.int i] s = (.ok hashSkipMark, s) := by
  have hl : es.length ≠ es₀.length := by
    intro hl; exact hm (by rw [keys_eq_of_length hsub hl]; exact List.mem_map_of_mem (List.getElem_mem hi))
  have hf : es.findIdx? (fun p => decide (p.1 = es₀[i].1)) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro x hx
    simpa using fun h => hm (List.mem_map.2 ⟨x, hx, h⟩)
  simp [hashSkipW, hashSkipArg, hg, hl, List.getElem?_eq_getElem hi, hf]

/-- `h.each { |k, v| ... }` の繰り返しの不変条件（ブロックが組を消し、値を書き換えてよい版）。各回の前のいまの組 `es` のキーの並びは
始めたときの組 `es₀` のキーの並びの部分列で、`es₀` の `i` 番目のキーが `es` に残っていれば、そのキーのいまの組 `e` で
ブロックが成功して `I (i + 1)` を保ち、消えていれば飛ばしても `I (i + 1)` が成り立つなら、繰り返しは `I es₀.length` で終わる。 -/
theorem blockLoop_hash_key_inv {blk : List Value → St → Outcome Value} {a : Nat} {es₀ : List (Value × Value)} {d : Value}
    {m : Nat} (hnd : (es₀.map Prod.fst).Nodup)
    (I : Nat → St → Prop)
    (hh : ∀ i s, I i s → ∃ es, hashGet s.heap a = some (es, d, m) ∧ (es.map Prod.fst).Sublist (es₀.map Prod.fst))
    (hstep : ∀ i (hi : i < es₀.length) s es e, I i s → hashGet s.heap a = some (es, d, m) → e ∈ es → e.1 = es₀[i].1 →
      ∃ v s', blk [e.1, e.2] s = (.ok v, s') ∧ I (i + 1) s')
    (hskip : ∀ i (hi : i < es₀.length) s es, I i s → hashGet s.heap a = some (es, d, m) → es₀[i].1 ∉ es.map Prod.fst →
      I (i + 1) s) :
    ∀ n i s, es₀.length - i < n → i ≤ es₀.length → I i s →
      ∃ ws s', blockLoop (hashSkipW es₀ a (hashEntryBlk blk a)) (timesNext es₀.length) i n s = (.ok ws, s') ∧
        I es₀.length s' := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    obtain ⟨es, hg, hsub⟩ := hh i s hI
    by_cases hlt : i < es₀.length
    · by_cases hm : es₀[i].1 ∈ es.map Prod.fst
      · obtain ⟨e, he, hk⟩ := List.mem_map.1 hm
        obtain ⟨v, s1, h1, hI1⟩ := hstep i hlt s es e hI hg he hk
        obtain ⟨ws, s2, h2, hI2⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
        refine ⟨v :: ws, s2, ?_, hI2⟩
        simp [blockLoop, timesNext, hlt, hashSkipW_key_mem hnd hlt hg hsub he hk, h1, h2]
      · obtain ⟨ws, s2, h2, hI2⟩ := ih (i + 1) s (by omega) (by omega) (hskip i hlt s es hI hg hm)
        refine ⟨hashSkipMark :: ws, s2, ?_, hI2⟩
        simp [blockLoop, timesNext, hlt, hashSkipW_key_not_mem hlt hg hsub hm, h2]
    · have hi' : i = es₀.length := by omega
      subst hi'
      refine ⟨[], s, ?_, hI⟩
      simp [blockLoop, timesNext]

/-- `h.each { |k, v| ... }`（ブロックが組を消し、値を書き換えてよい版）: 始めたときの組 `es₀` のキーが重ならず、`each` の数を
1つ増やした状態で `I 0` が成り立ち、各回が `blockLoop_hash_key_inv` の条件を満たすなら、`h` を返し、最後の状態の `each` の数を
1つ減らしたものが結果の状態。 -/
theorem each_hash_key_inv {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Nat} {es₀ : List (Value × Value)}
    {d : Value} {m : Nat} {bound : Nat} {st : St} (hnd : (es₀.map Prod.fst).Nodup)
    (I : Nat → St → Prop) (h0 : hashGet st.heap a = some (es₀, d, m))
    (hh : ∀ i s, I i s → ∃ es, hashGet s.heap a = some (es, d, m + 1) ∧ (es.map Prod.fst).Sublist (es₀.map Prod.fst))
    (hstep : ∀ i (hi : i < es₀.length) s es e, I i s → hashGet s.heap a = some (es, d, m + 1) → e ∈ es → e.1 = es₀[i].1 →
      ∃ v s', blk [e.1, e.2] s = (.ok v, s') ∧ I (i + 1) s')
    (hskip : ∀ i (hi : i < es₀.length) s es, I i s → hashGet s.heap a = some (es, d, m + 1) →
      es₀[i].1 ∉ es.map Prod.fst → I (i + 1) s)
    (hbound : es₀.length < bound) (hI0 : I 0 (hashIterSet (· + 1) a st)) :
    ∃ s', blockSendO mode blk bound (.ref "Hash" a) "each" [] st = (.ok (.ref "Hash" a), hashIterSet (· - 1) a s') ∧
      I es₀.length s' := by
  obtain ⟨ws, s', h, hI⟩ := blockLoop_hash_key_inv hnd I hh hstep hskip bound 0 _ (by omega) (by omega) hI0
  refine ⟨s', ?_, hI⟩
  simp [blockSendO, hashEachO, hashIterO, h0, h]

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
  refine each_hash_key_inv hnd I h0 (fun i s hI => ?_) (fun i hi s es e hI hg he hk => ?_)
    (fun i hi s es hI hg hm => hskip i hi s es hI hg fun h => hm (List.mem_map_of_mem h)) hbound hI0
  · obtain ⟨es, hg, hsub⟩ := hh i s hI; exact ⟨es, hg, hsub.map _⟩
  · obtain ⟨es', hg', hsub⟩ := hh i s hI
    rw [hg] at hg'; cases hg'
    have : e = es₀[i] := eq_of_mem_of_fst_eq hnd (hsub.subset he) (List.getElem_mem hi) hk
    subst this
    exact hstep i hi s es hI hg he

end SpinelSem
