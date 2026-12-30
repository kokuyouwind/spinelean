import SpinelSem.EvalEqns

/-! # 凍結したオブジェクトは書き換わらない（docs/decisions/2026-12-22-freeze.md）

凍結した配列・Hash への組み込みのメソッド（ブロックなし）は、どの名前・どの引数でも、その中身と凍結の印を変えない。
書き換えるメソッドは正常に終わらず、状態を1つも変えない。読むメソッドの値は、凍結していないときと同じ。 -/

namespace SpinelSem

/-! ## 凍結をといて戻す -/

theorem heapThaw_getElem? (h : Heap) (a : Nat) : (heapThaw h)[a]? = (h[a]?).map HeapObj.thaw := by
  simp [heapThaw]

/-- といてから何も変えずに戻すと、元のヒープ。 -/
theorem heapRefreeze_thaw (h : Heap) : heapRefreeze h (heapThaw h) = h := by
  induction h with
  | nil => rfl
  | cons o h ih =>
    have ih' : heapRefreeze h (List.map HeapObj.thaw h) = h := ih
    cases o <;> simp [heapThaw, heapRefreeze, HeapObj.thaw, ih']

/-- 戻したヒープでは、凍結していたものが元のまま。 -/
theorem heapRefreeze_getElem? {h₀ : Heap} {a : Nat} {o : HeapObj} {b : Bool} (hf : h₀[a]? = some (.frozen o b)) :
    ∀ {h : Heap}, a < h.length → (heapRefreeze h₀ h)[a]? = some (.frozen o b) := by
  induction h₀ generalizing a with
  | nil => simp at hf
  | cons p h₀ ih =>
    intro h ha
    cases h with
    | nil => simp at ha
    | cons q h =>
      cases a with
      | zero =>
        obtain rfl : p = .frozen o b := by simpa using hf
        simp [heapRefreeze]
      | succ a =>
        have := ih (a := a) (by simpa using hf) (h := h) (by simpa using ha)
        cases p <;> simpa [heapRefreeze] using this

/-- 書き換えできる String の中身は、凍結をといても同じ。 -/
theorem strGet_thaw {h : Heap} {a : Nat} {t : String} (hs : strGet h a = some t) : strGet (heapThaw h) a = some t := by
  unfold strGet at hs
  unfold strGet
  rw [heapThaw_getElem?]
  split at hs <;> simp_all [HeapObj.thaw]

theorem isFrozenAt_of {h : Heap} {a : Nat} {o : HeapObj} {b : Bool} (hf : h[a]? = some (.frozen o b)) : isFrozenAt h a = true := by
  simp [isFrozenAt, hf]

/-! ## 組み込みのメソッドは凍結したものを変えない -/

section
variable {muts ifs : List String} {v : Value} {a : Nat} {f : String} {same : Heap → Heap → Bool} {run : St → Outcome Value}
  {st : St} {o : HeapObj} {b : Bool}

/-- `frozenSendO` は番地 `a` のものを変えない（`run` がどんな定義でも）。 -/
theorem frozenSendO_keeps (hf : st.heap[a]? = some (.frozen o b))
    (hsame : ∀ h, same (heapThaw st.heap) h = true → a < h.length) :
    (frozenSendO muts ifs v a f same run st).2.heap[a]? = st.heap[a]? := by
  unfold frozenSendO
  rw [ite_eq_left (isFrozenAt_of hf)]
  dsimp only
  split
  · split
    · rfl
    · split
      · rename_i hs
        rw [hf]
        exact heapRefreeze_getElem? hf (hsame _ hs)
      · split <;> rfl
  · split
    · rfl
    · split <;> rfl

/-- `muts` の名前のメソッドは、正常に終わらず、状態を変えない。 -/
theorem frozenSendO_mut (hm : muts.contains f = true) : ∃ e, frozenSendO muts ifs v a f same run st = (.error e, st) := by
  unfold frozenSendO
  split
  · dsimp only
    split
    · exact ⟨_, rfl⟩
    · repeat' split
      all_goals exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- `muts` の名前のメソッドは、凍結していないときに正常に終わる引数なら FrozenError。 -/
theorem frozenSendO_mut_err (hf : st.heap[a]? = some (.frozen o b)) (hm : muts.contains f = true) {w : Value} {s : St}
    (hr : run { st with heap := heapThaw st.heap } = (.ok w, s)) :
    frozenSendO muts ifs v a f same run st = (.error (frozenErr st.heap v), st) := by
  unfold frozenSendO
  rw [ite_eq_left (isFrozenAt_of hf)]
  simp only [hr]
  rw [ite_eq_left hm]

/-- ヒープを変えないメソッドの値は、凍結していないときと同じ。 -/
theorem frozenSendO_read (hf : st.heap[a]? = some (.frozen o b)) (hm : muts.contains f = false) {w : Value}
    (hsame : same (heapThaw st.heap) (heapThaw st.heap) = true)
    (hr : run { st with heap := heapThaw st.heap } = (.ok w, { st with heap := heapThaw st.heap })) :
    frozenSendO muts ifs v a f same run st = (.ok w, st) := by
  unfold frozenSendO
  rw [ite_eq_left (isFrozenAt_of hf)]
  simp only [hr, hm, hsame, heapRefreeze_thaw]
  simp

end

section Arr
variable {mode : IntMode} {a : Nat} {f : String} {vs : List Value} {st : St} {xs : List Value} {b : Bool}

theorem arrGet_frozen {h : Heap} (hf : h[a]? = some (.frozen (.arr xs) b)) : arrGet h a = none := by simp [arrGet, hf]

theorem arrGet_thaw {h : Heap} (hf : h[a]? = some (.frozen (.arr xs) b)) : arrGet (heapThaw h) a = some xs := by
  simp [arrGet, heapThaw_getElem?, hf, HeapObj.thaw]

theorem lt_of_arrGet {h : Heap} (hg : arrGet h a = some xs) : a < h.length := by
  rcases Nat.lt_or_ge a h.length with hl | hl
  · exact hl
  · simp [arrGet, List.getElem?_eq_none hl] at hg

theorem arraySendO_frozen (hf : st.heap[a]? = some (.frozen (.arr xs) b)) :
    arraySendO mode a f vs st = arrFrozenO mode a f vs st := by
  unfold arraySendO
  rw [arrGet_frozen hf]

/-- **凍結した配列は、どの組み込みのメソッド（ブロックなし）を呼んでも変わらない。** -/
theorem arraySendO_frozen_keeps (hf : st.heap[a]? = some (.frozen (.arr xs) b)) :
    (arraySendO mode a f vs st).2.heap[a]? = some (.frozen (.arr xs) b) := by
  rw [arraySendO_frozen hf, arrFrozenO, frozenSendO_keeps hf, hf]
  intro h hs
  rw [arrGet_thaw hf] at hs
  exact lt_of_arrGet (of_decide_eq_true hs).symm

theorem frozenStoreName_of_ne (hf : f ≠ "[]=") : frozenStoreName mode f vs = f := by
  unfold frozenStoreName
  split <;> simp_all

theorem frozenStoreName_mut (hm : arrMutNames.contains f = true) :
    ("%store" :: arrMutNames).contains (frozenStoreName mode f vs) = true := by
  unfold frozenStoreName
  split
  · split <;> decide
  · rw [List.contains_cons, hm, Bool.or_true]

/-- **凍結した配列を書き換えるメソッドは、正常に終わらず、状態を変えない。** -/
theorem arraySendO_frozen_mut (hf : st.heap[a]? = some (.frozen (.arr xs) b)) (hm : arrMutNames.contains f = true) :
    ∃ e, arraySendO mode a f vs st = (.error e, st) := by
  rw [arraySendO_frozen hf]
  exact frozenSendO_mut (frozenStoreName_mut hm)

/-- 凍結した配列への `xs << v` は FrozenError。 -/
theorem arr_push_frozen (hf : st.heap[a]? = some (.frozen (.arr xs) b)) (v : Value) :
    arraySendO mode a "<<" [v] st = (.error (frozenErr st.heap (.ref "Array" a)), st) := by
  rw [arraySendO_frozen hf, arrFrozenO, frozenStoreName_of_ne (by decide)]
  exact frozenSendO_mut_err hf (by decide) (by simp only [arrGet_thaw hf]; rfl)

/-- 凍結した配列の `length` は、中身の長さ。 -/
theorem arr_length_frozen (hf : st.heap[a]? = some (.frozen (.arr xs) b)) :
    arraySendO mode a "length" [] st = (.ok (.int xs.length), st) := by
  rw [arraySendO_frozen hf, arrFrozenO, frozenStoreName_of_ne (by decide)]
  exact frozenSendO_read hf (by decide) (by simp) (by simp only [arrGet_thaw hf])

/-- **凍結した配列への `a[i] = v` で、負の添字が範囲の外なら、CRuby では凍結より先に IndexError。** -/
theorem arr_set_frozen_low (hf : st.heap[a]? = some (.frozen (.arr xs) b)) {i : Int} (v : Value) (hlo : -(2 ^ 62) ≤ i)
    (hi : i < -(xs.length : Int)) :
    arraySendO .cruby a "[]=" [.int i, v] st =
      (.error (.exc "IndexError" s!"index {i} too small for array; minimum: {-(xs.length : Int)}"), st) := by
  have hn : i < 0 := by omega
  have hj : normIndex xs.length i < 0 := by simp only [normIndex, hn, ite_true]; omega
  have h64 : inInt64 i = true := by
    have h1 : int64Min ≤ i := by unfold int64Min; omega
    have h2 : i ≤ int64Max := by unfold int64Max; omega
    simp only [inInt64, h1, h2, decide_true, Bool.and_self]
  have hs : arrSet xs i v = .error (.exc "IndexError" s!"index {i} too small for array; minimum: {-(xs.length : Int)}") := by
    simp only [arrSet, hj, h64, ite_true]
  have hname : frozenStoreName .cruby "[]=" [.int i, v] = "%store" := by simp [frozenStoreName, hn]; omega
  rw [arraySendO_frozen hf, arrFrozenO, hname]
  unfold frozenSendO
  rw [ite_eq_left (isFrozenAt_of hf)]
  simp only [arrGet_thaw hf, hs, aryHugeIdx]
  rfl

/-- **凍結した配列への `a[i] = v` は、範囲の中の添字なら FrozenError。** Spinel でも同じ。 -/
theorem arr_set_frozen_in (hf : st.heap[a]? = some (.frozen (.arr xs) b)) {i : Int} (v : Value) (hlo : -(xs.length : Int) ≤ i)
    (hi : i < xs.length) :
    arraySendO mode a "[]=" [.int i, v] st = (.error (frozenErr st.heap (.ref "Array" a)), st) := by
  have hj : ¬ normIndex xs.length i < 0 := by unfold normIndex; split <;> omega
  have hj' : normIndex xs.length i < xs.length := by unfold normIndex; split <;> omega
  rw [arraySendO_frozen hf]
  exact frozenSendO_mut_err hf (frozenStoreName_mut (by decide))
    (by simp only [arrGet_thaw hf, arrSet, hj, hj', ite_true, ite_false]; rfl)

end Arr

section Hash
variable {a : Nat} {f : String} {vs : List Value} {st : St} {es : List (Value × Value)} {d : Value} {n : Nat} {b : Bool}

theorem hashGet_frozen {h : Heap} (hf : h[a]? = some (.frozen (.hash es d n) b)) : hashGet h a = none := by simp [hashGet, hf]

theorem idHashGetF_frozen {h : Heap} (hf : h[a]? = some (.frozen (.hash es d n) b)) : idHashGetF h a = none := by
  simp [idHashGetF, hf]

theorem hashGet_thaw {h : Heap} (hf : h[a]? = some (.frozen (.hash es d n) b)) : hashGet (heapThaw h) a = some (es, d, n) := by
  simp [hashGet, heapThaw_getElem?, hf, HeapObj.thaw]

/-- **凍結した Hash は、どの組み込みのメソッド（ブロックなし）を呼んでも変わらない。** -/
theorem hashSendO_frozen_keeps (hf : st.heap[a]? = some (.frozen (.hash es d n) b)) :
    (hashSendO a f vs st).2.heap[a]? = some (.frozen (.hash es d n) b) := by
  unfold hashSendO
  simp only [hashGet_frozen hf, idHashGetF_frozen hf]
  rw [frozenSendO_keeps hf, hf]
  intro h hs
  rw [hashGet_thaw hf] at hs
  rcases Nat.lt_or_ge a h.length with hl | hl
  · exact hl
  · have := of_decide_eq_true hs
    simp [hashGet, List.getElem?_eq_none hl] at this

/-- **凍結した Hash を書き換えるメソッドは、正常に終わらず、状態を変えない。** -/
theorem hashSendO_frozen_mut (hf : st.heap[a]? = some (.frozen (.hash es d n) b)) (hm : hashMutNames.contains f = true) :
    ∃ e, hashSendO a f vs st = (.error e, st) := by
  unfold hashSendO
  simp only [hashGet_frozen hf, idHashGetF_frozen hf]
  exact frozenSendO_mut hm

end Hash

/-! ## `freeze` -/

/-- 配列の `freeze` は配列そのものを返し、中身を凍結の印で包む。 -/
theorem freezeO_arr {a : Nat} {xs : List Value} {st : St} (msgs : Bool) (h : arrGet st.heap a = some xs) :
    freezeO msgs (.ref "Array" a) st = (.ok (.ref "Array" a), st.setHeap a (.frozen (.arr xs) msgs)) := by
  have : st.heap[a]? = some (.arr xs) := by
    unfold arrGet at h; split at h <;> simp_all
  simp [freezeO, this]

/-- **`xs.freeze` の後の `xs << v` は、いつも FrozenError で、何も変えない。** -/
theorem freeze_then_push {mode : IntMode} {a : Nat} {xs : List Value} {st st' : St} {msgs : Bool} {w v : Value}
    (h : arrGet st.heap a = some xs) (hz : freezeO msgs (.ref "Array" a) st = (.ok w, st')) :
    arraySendO mode a "<<" [v] st' = (.error (frozenErr st'.heap (.ref "Array" a)), st') := by
  rw [freezeO_arr msgs h] at hz
  injection hz with _ hz
  subst hz
  have hl := lt_of_arrGet h
  exact arr_push_frozen (xs := xs) (b := msgs) (by simp [St.setHeap, hl]) v

/-- 凍結したオブジェクトのインスタンス変数への代入は FrozenError で、何も変えない。 -/
theorem ivarSetO_frozen {st : St} {x : String} {v : Value} {a : Nat} {fs : List (String × Value)} {b : Bool}
    (hr : curRef st.env = some a) (hf : st.heap[a]? = some (.frozen (.fields fs) b)) :
    ivarSetO st x v = (.error (frozenErr st.heap (curSelf st.env)), st) := by
  simp [ivarSetO, hr, fieldsGet, fieldsGetF, hf]

end SpinelSem
