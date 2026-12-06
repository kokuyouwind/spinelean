import SpinelSem.StringRangeStepLemmas
import SpinelSem.BlockSplatLemmas

/-!
# 段階120: String の Range の String の幅の `step` の一般の仕様

docs/decisions/2026-12-06-string-plus-step.md。段階119 で意味論に入れた、String の幅 `t` の `(b..e).step(t) { ... }`
（CRuby 4.0.4 の `range_step` の `+` で進む枝、`strPlusNext`）の一般の仕様。`i` 番目の値は始まりに幅を `i` 回つないだ文字列
`plusStr b t i` で、どこまで渡すかは始まりと終わりの辞書順で決まる。

- `charsCmp_append_left`・`charsCmp_prefix`: 共通の前置きは比べ方を変えず、真の前置きは前に来る
- `strPlusNext_desc`・`strPlusNext_same`・`strPlusNext_asc`: 始まりが終わりより後なら何も渡さず、同じなら端を含むときだけ始まりを1つ、
  前なら終わりとの比べ（`plusIn`）が成り立つ値を渡す
- `plusIn_mono`: 一度渡さなくなった値のあとは渡さない（真の前置きは前に来るので）。渡す値は先頭からの続きの番号
- `strPlusNext_reach`: 終わりが始まりに幅をちょうど `m` 回つないだ文字列なら、`m` 番目まで（端を含まなければ `m - 1` 番目まで）
- `str_plus_step_inv`: 最初の `N` 個を渡して `N` 番目で止まるなら、ブロックが不変条件を進めるとき受け手を返して `I N` で終わる
-/

namespace SpinelSem

/-! ## 辞書順と前置き -/

/-- 共通の前置きは比べ方を変えない。 -/
theorem charsCmp_append_left : ∀ (u v w : List Char), charsCmp (u ++ v) (u ++ w) = charsCmp v w
  | [], _, _ => rfl
  | a :: u, v, w => by simp [charsCmp, charsCmp_append_left u v w]

/-- 空の並びとの比べ。 -/
theorem charsCmp_nil_left (w : List Char) : charsCmp [] w = if w = [] then 0 else -1 := by
  cases w <;> simp [charsCmp]

theorem charsCmp_nil_right (w : List Char) : charsCmp w [] = if w = [] then 0 else 1 := by
  cases w <;> simp [charsCmp]

/-- 真の前置きは前に来る。 -/
theorem charsCmp_prefix (u w : List Char) (hw : w ≠ []) : charsCmp u (u ++ w) = -1 := by
  have := charsCmp_append_left u [] w
  simp only [List.append_nil] at this
  rw [this, charsCmp_nil_left]
  simp [hw]

/-- 真の前置きのあとに伸ばした並びは後に来る。 -/
theorem charsCmp_prefix_swap (u w : List Char) (hw : w ≠ []) : charsCmp (u ++ w) u = 1 := by
  have := charsCmp_append_left u w []
  simp only [List.append_nil] at this
  rw [this, charsCmp_nil_right]
  simp [hw]

/-- 後に来る並びを伸ばしても後に来る。 -/
theorem charsCmp_append_of_gt : ∀ (u e w : List Char), charsCmp u e = 1 → charsCmp (u ++ w) e = 1
  | [], e, _, h => by cases e <;> simp [charsCmp] at h
  | _ :: _, [], _, _ => rfl
  | a :: u, c :: e, w, h => by
    simp only [charsCmp, List.cons_append] at h ⊢
    by_cases h1 : a.toNat < c.toNat
    · simp [h1] at h
    · by_cases h2 : c.toNat < a.toNat
      · simp [h1, h2]
      · simp only [h1, h2, ite_false] at h ⊢
        exact charsCmp_append_of_gt u e w h

/-- 比べた値は -1・0・1 のどれか。 -/
theorem charsCmp_cases : ∀ (u e : List Char), charsCmp u e = -1 ∨ charsCmp u e = 0 ∨ charsCmp u e = 1
  | [], [] => by simp [charsCmp]
  | [], _ :: _ => by simp [charsCmp]
  | _ :: _, [] => by simp [charsCmp]
  | a :: u, c :: e => by
    simp only [charsCmp]
    split
    · simp
    · split
      · simp
      · exact charsCmp_cases u e

/-! ## 始まりに幅をつないだ値 -/

/-- 始まり `b` に幅 `t` を `i` 回つないだ文字列（`strPlusNext` の `i` 番目の値）。 -/
def plusStr (b t : String) (i : Nat) : String := b ++ String.join (List.replicate i t)

theorem plusStr_toList (b t : String) (i : Nat) :
    (plusStr b t i).toList = b.toList ++ (List.replicate i t.toList).flatten := by
  simp [plusStr, String.toList_join, List.flatMap, List.map_replicate]

@[simp] theorem plusStr_zero (b t : String) : plusStr b t 0 = b := by simp [plusStr]

/-- `j` 番目は `i` 番目に幅を `j - i` 回つないだもの。 -/
theorem plusStr_toList_add (b t : String) (i k : Nat) :
    (plusStr b t (i + k)).toList = (plusStr b t i).toList ++ (List.replicate k t.toList).flatten := by
  rw [plusStr_toList, plusStr_toList, List.append_assoc]
  congr 1
  induction i with
  | zero => simp
  | succ i ih => simp [Nat.succ_add, List.replicate_succ, ih]

/-- 長さは `b.length + i * t.length`。 -/
theorem plusStr_length (b t : String) (i : Nat) : (plusStr b t i).length = b.length + i * t.length := by
  rw [← String.length_toList, plusStr_toList]
  simp [List.length_flatten, List.map_replicate, String.length_toList]

theorem flatten_replicate_ne_nil {t : String} (ht : t ≠ "") {k : Nat} (hk : 0 < k) :
    (List.replicate k t.toList).flatten ≠ [] := by
  intro h
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [List.replicate_succ, List.flatten_cons, List.append_eq_nil_iff] at h
  exact ht (String.ext (by simpa using h.1))

/-- 幅が空でなければ、`i` 番目と `m` 番目の比べは番号の比べと同じ。 -/
theorem charsCmp_plusStr {t : String} (ht : t ≠ "") (b : String) (i m : Nat) :
    charsCmp (plusStr b t i).toList (plusStr b t m).toList = if i < m then -1 else if i = m then 0 else 1 := by
  rcases Nat.lt_trichotomy i m with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, m = i + k := ⟨m - i, by omega⟩
    rw [plusStr_toList_add, charsCmp_prefix _ _ (flatten_replicate_ne_nil ht (by omega))]
    simp [h]
  · subst h; simp [charsCmp_self]
  · obtain ⟨k, rfl⟩ : ∃ k, i = m + k := ⟨i - m, by omega⟩
    rw [plusStr_toList_add, charsCmp_prefix_swap _ _ (flatten_replicate_ne_nil ht (by omega))]
    simp only [show ¬ m + k < m by omega, show m + k ≠ m by omega, ite_false]

/-! ## `strPlusNext` の場合分け -/

/-- 始まりが終わりより前のときに `i` 番目を渡すか: 終わりより前か、端を含めば終わりと同じ。 -/
def plusIn (b t e : String) (x : Bool) (i : Nat) : Bool :=
  charsCmp (plusStr b t i).toList e.toList = -1 || (!x && charsCmp (plusStr b t i).toList e.toList = 0)

/-- **始まりが終わりより後なら何も渡さない**（幅によらない。`b + t` は `b` より前に来ないので）。 -/
theorem strPlusNext_desc {b t e : String} {x : Bool} (h : charsCmp b.toList e.toList = 1) (i : Nat) (s : St) :
    strPlusNext b t (some e) x i s = none := by
  have hbt : charsCmp b.toList (b.toList ++ t.toList) ≠ 1 := by
    by_cases ht : t.toList = []
    · rw [ht, List.append_nil, charsCmp_self]; decide
    · rw [charsCmp_prefix _ _ ht]; decide
  simp [strPlusNext, h]
  intro h1; exact absurd h1.symm hbt

/-- **始まりと終わりが同じなら、端を含むときだけ始まりを1つ渡す。** -/
theorem strPlusNext_same {b t e : String} {x : Bool} (h : charsCmp b.toList e.toList = 0) (i : Nat) (s : St) :
    strPlusNext b t (some e) x i s = if !x && i = 0 then some (.str b) else none := by
  simp [strPlusNext, h]

/-- **始まりが終わりより前で幅が空でなければ、`i` 番目は `plusIn` が成り立つとき `plusStr b t i`。** -/
theorem strPlusNext_asc {b t e : String} {x : Bool} (h : charsCmp b.toList e.toList = -1) (ht : t ≠ "") (i : Nat) (s : St) :
    strPlusNext b t (some e) x i s = if plusIn b t e x i then some (.str (plusStr b t i)) else none := by
  have hbt : charsCmp b.toList (b ++ t).toList = -1 := by
    rw [String.toList_append, charsCmp_prefix]
    intro h0; exact ht (String.ext (by simpa using h0))
  simp only [strPlusNext, h, hbt, plusIn]
  simp only [plusStr]
  split <;> simp_all

/-- **一度渡さなくなったら、そのあとも渡さない**（幅が空でなければ）。渡す値はいつも先頭からの続きの番号。 -/
theorem plusIn_mono {b t e : String} {x : Bool} (ht : t ≠ "") {i j : Nat} (hij : i ≤ j) (hi : plusIn b t e x i = false) :
    plusIn b t e x j = false := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
  simp only [plusIn, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff, Bool.not_eq_false'] at hi ⊢
  rcases charsCmp_cases (plusStr b t i).toList e.toList with h | h | h
  · exact absurd h hi.1
  · have hx : x = true := by
      rcases hi.2 with hx | hx
      · exact hx
      · exact absurd h hx
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simpa using hi
    · have he : e.toList = (plusStr b t i).toList := (charsCmp_eq_zero _ _ h).symm
      rw [plusStr_toList_add, he, charsCmp_prefix_swap _ _ (flatten_replicate_ne_nil ht hk)]
      simp [hx]
  · rw [plusStr_toList_add, charsCmp_append_of_gt _ _ _ h]
    simp

/-- **終わりが始まりに幅をちょうど `m` 回つないだ文字列なら**、`m` 番目まで（端を含まなければ `m - 1` 番目まで）渡す。 -/
theorem strPlusNext_reach {b t : String} (ht : t ≠ "") (m : Nat) (x : Bool) (i : Nat) (s : St) :
    strPlusNext b t (some (plusStr b t m)) x i s =
      if i < m + (if x then 0 else 1) then some (.str (plusStr b t i)) else none := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [strPlusNext_same (by simpa using charsCmp_self b.toList)]
    cases x <;> by_cases hi : i = 0 <;> simp [hi]
  · have hb : charsCmp b.toList (plusStr b t m).toList = -1 := by
      simpa [hm] using charsCmp_plusStr ht b 0 m
    rw [strPlusNext_asc hb ht]
    simp only [plusIn, charsCmp_plusStr ht]
    cases x <;> by_cases h1 : i < m <;> by_cases h2 : i = m <;> simp [h1, h2] <;> omega

/-! ## 繰り返し -/

/-- 番号だけで決まる値を、最初の `N` 個渡して `N` 番目で止まる `blockLoop` の不変条件。 -/
theorem blockLoop_fun_inv {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} {f : Nat → Value} {N : Nat}
    (hlt : ∀ i s, i < N → next i s = some (f i)) (hge : ∀ s, next N s = none) (I : Nat → St → Prop)
    (hstep : ∀ i, i < N → ∀ s, I i s → ∃ v s', blk [f i] s = (.ok v, s') ∧ I (i + 1) s') :
    ∀ n i s, N - i < n → i ≤ N → I i s → ∃ ws s', blockLoop blk next i n s = (.ok ws, s') ∧ I N s' := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    by_cases hl : i < N
    · obtain ⟨v, s1, h1, hI1⟩ := hstep i hl s hI
      obtain ⟨ws, s2, h2, hI2⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
      exact ⟨v :: ws, s2, by simp [blockLoop, hlt i s hl, h1, h2], hI2⟩
    · obtain rfl : i = N := by omega
      exact ⟨[], s, by simp [blockLoop, hge], hI⟩

/-- String の Range の String の幅の `step { ... }` は `strPlusNext` を `blockLoop` で回す。 -/
theorem blockSendO_srange_plus (mode : IntMode) (blk : List Value → St → Outcome Value) (bound : Nat) (a b t : String)
    (x : Bool) (st : St) : blockSendO mode blk bound (.frange (.str a) (.str b) x) "step" [.str t] st =
      catchBrkO (blockLoop blk (strPlusNext a t (some b) x) 0 bound st)
        (fun _ st' => (.ok (.frange (.str a) (.str b) x), st')) := rfl

/-- String の Range の String の幅の `step { ... }` の呼び出しは `blockSendO_srange_plus` の形。 -/
theorem sendBlock_srange_plus (call : Callee) (a b t : String) (x : Bool) (blk : Block) :
    sendBlock call (.frange (.str a) (.str b) x) "step" [.str t] blk c st =
      catchBrkO (blockLoop (fun ws s => blk.run ws c s) (strPlusNext a t (some b) x) 0 c.fuel st)
        (fun _ st' => (.ok (.frange (.str a) (.str b) x), st')) := by
  rw [sendBlock_frange (hb := frangeBlockFallback_str_step a _), blockSendO_srange_plus]

/-- **String の幅の `step` の不変条件**: 最初の `N` 個（`plusStr b t i`）を渡して `N` 番目で止まり（`strPlusNext` について。
`strPlusNext_desc`・`strPlusNext_same`・`strPlusNext_asc`・`strPlusNext_reach` で決まる）、`i` 番目でブロックが成功して不変条件を
進めれば、受け手を返して `I N` で終わる。`N` が上限より少ないこと。 -/
theorem str_plus_step_inv {mode : IntMode} {blk : List Value → St → Outcome Value} {bound : Nat} {b e t : String} {x : Bool}
    {N : Nat} {st : St}
    (hlt : ∀ i s, i < N → strPlusNext b t (some e) x i s = some (.str (plusStr b t i)))
    (hge : ∀ s, strPlusNext b t (some e) x N s = none) (I : Nat → St → Prop)
    (hstep : ∀ i, i < N → ∀ s, I i s → ∃ v s', blk [.str (plusStr b t i)] s = (.ok v, s') ∧ I (i + 1) s')
    (hbound : N < bound) (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.frange (.str b) (.str e) x) "step" [.str t] st =
      (.ok (.frange (.str b) (.str e) x), s') ∧ I N s' := by
  obtain ⟨ws, s', h, hI⟩ := blockLoop_fun_inv (f := fun i => .str (plusStr b t i)) hlt hge I hstep bound 0 st (by omega)
    (by omega) h0
  exact ⟨s', by rw [blockSendO_srange_plus, h]; rfl, hI⟩

end SpinelSem
