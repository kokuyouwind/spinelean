import SpinelSem.HashLemmas

/-!
# Hash のブロックなしのメソッドの続きの補題

docs/decisions/2026-12-12-hash-methods.md。評価器は `hashSendMore`（`hashSendCore` が扱わない名前）と `hashMissO`（キーが Array・Hash）。

- `evalBinOp_eq_mode`・`eqH_mode`: `==` の比べ方は Integer の範囲のモードによらない（`hashValEq` が CRuby モードの `eqH` で比べてよい理由）
- `hashLookup_append`・`hashLookup_hashInsert`: 組の列をつないだもの・組を足したものを探す
- `hashLookup_merge`: `merge` の結果を探すと、引数の Hash にあればその値、なければ元の Hash の値
- `hashSendO_merge`・`hashSendO_values_at`・`hashSendO_key`: Hash へのそれぞれの呼び出し
-/

namespace SpinelSem

/-- `==` の比べ方はモードによらない（Integer・Float の `==` はモードを読まない）。 -/
theorem evalBinOp_eq_mode (m m' : IntMode) (v w : Value) : evalBinOp m .eq v w = evalBinOp m' .eq v w := by
  cases v <;> cases w <;> rfl

/-- `eqH` はモードによらない。 -/
theorem eqH_mode (m m' : IntMode) (h : Heap) : ∀ n v w, eqH m h n v w = eqH m' h n v w
  | 0, _, _ => rfl
  | n + 1, v, w => by
    simp only [eqH, evalBinOp_eq_mode m m', eqH_mode m m' h n]

/-- `hashValEq` はどのモードの `eqH` とも同じ。 -/
theorem hashValEq_eq (m : IntMode) (h : Heap) (v w : Value) : hashValEq h v w = eqH m h (h.length + 1) v w :=
  eqH_mode .cruby m h _ v w

/-- つないだ組の列を探すと、前の列にあればその値、なければ後ろの列の値。 -/
theorem hashLookup_append (xs ys : List (Value × Value)) (j : Value) :
    hashLookup (xs ++ ys) j = (hashLookup xs j).or (hashLookup ys j) := by
  induction xs with
  | nil => simp [hashLookup]
  | cons p xs ih =>
    simp only [hashLookup, List.cons_append, List.map_cons, List.map_append, List.lookup] at ih ⊢
    cases keyNorm j == keyNorm p.1 <;> simp [ih]

/-- `es.map (置き換え)` を探す（`hashInsert` のキーがあるときの形）。 -/
theorem hashLookup_map_replace (es : List (Value × Value)) (k v j : Value) :
    hashLookup (es.map (fun p => if keyNorm p.1 = keyNorm k then (p.1, v) else p)) j =
      if keyNorm j = keyNorm k then (if (hashLookup es k).isSome then some v else none) else hashLookup es j := by
  induction es with
  | nil => simp [hashLookup]
  | cons p es ih =>
    simp only [hashLookup, List.map_cons, List.lookup] at ih ⊢
    have e1 : (if keyNorm p.1 = keyNorm k then (p.1, v) else p).1 = p.1 := by split <;> rfl
    rw [e1]
    by_cases hj : keyNorm j = keyNorm p.1
    · have hb : (keyNorm j == keyNorm p.1) = true := by simp [hj]
      rw [hb]
      by_cases hp : keyNorm p.1 = keyNorm k
      · have hb2 : (keyNorm k == keyNorm p.1) = true := by simp [hp]
        rw [hb2]
        simp [hp, hj]
      · have hjk : ¬ keyNorm j = keyNorm k := fun e => hp (hj ▸ e)
        simp [hp, hjk]
    · have hb : (keyNorm j == keyNorm p.1) = false := by simp [hj]
      rw [hb]
      simp only [ih]
      by_cases hjk : keyNorm j = keyNorm k
      · have hb2 : (keyNorm k == keyNorm p.1) = false := by simp [← hjk, hj]
        rw [hb2]
        simp only [hjk, if_true]
        congr
      · simp [hjk]

/-- `h[k] = v` の後の組を探すと、同じキー（`keyNorm` でそろえて）なら v、ほかは元のまま。 -/
theorem hashLookup_hashInsert (es : List (Value × Value)) (k v j : Value) :
    hashLookup (hashInsert es k v) j = if keyNorm j = keyNorm k then some v else hashLookup es j := by
  unfold hashInsert
  split
  · rename_i hs
    rw [hashLookup_map_replace]
    by_cases hj : keyNorm j = keyNorm k <;> simp [hj, hs]
  · rename_i hs
    rw [hashLookup_append]
    have hn : hashLookup es k = none := by simpa using hs
    by_cases hj : keyNorm j = keyNorm k
    · have hn' : (es.map (fun p => (keyNorm p.1, p.2))).lookup (keyNorm k) = none := hn
      simp [hj, hn', hashLookup, List.lookup]
    · have : (keyNorm j == keyNorm k) = false := by simp [hj]
      cases hashLookup es j <;> simp [hj, hashLookup, List.lookup, this]

/-- 組の列 `fs` を順に `hashInsert` で足した結果を探すと、`fs` の後ろのほうにあればその値、なければ元の値。 -/
theorem hashLookup_foldl_insert (fs es : List (Value × Value)) (j : Value) :
    hashLookup (fs.foldl (fun acc p => hashInsert acc p.1 p.2) es) j = (hashLookup fs.reverse j).or (hashLookup es j) := by
  induction fs generalizing es with
  | nil => simp [hashLookup]
  | cons p fs ih =>
    rw [List.foldl_cons, ih, hashLookup_hashInsert, List.reverse_cons, hashLookup_append]
    by_cases hj : keyNorm j = keyNorm p.1
    · cases hashLookup fs.reverse j <;> simp [hj, hashLookup, List.lookup]
    · have : (keyNorm j == keyNorm p.1) = false := by simp [hj]
      cases hashLookup fs.reverse j <;> simp [hj, hashLookup, List.lookup, this]

/-- `NormNodup fs`: `fs` のキーを `keyNorm` でそろえると重なりがない（Hash の組の列はいつもそう）。 -/
def NormNodup (fs : List (Value × Value)) : Prop := (fs.map (fun p => keyNorm p.1)).Nodup

theorem hashLookup_none_of_not_mem {fs : List (Value × Value)} {j : Value}
    (h : keyNorm j ∉ fs.map (fun p => keyNorm p.1)) : hashLookup fs j = none := by
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hb : (keyNorm j == keyNorm p.1) = false := by simp [h.1]
    simp only [hashLookup, List.map_cons, List.lookup, hb] at ih ⊢
    exact ih h.2

theorem hashLookup_reverse {fs : List (Value × Value)} (hd : NormNodup fs) (j : Value) :
    hashLookup fs.reverse j = hashLookup fs j := by
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    have hd' : NormNodup fs := (List.nodup_cons.mp hd).2
    have hp : keyNorm p.1 ∉ fs.map (fun p => keyNorm p.1) := (List.nodup_cons.mp hd).1
    rw [List.reverse_cons, hashLookup_append, ih hd']
    by_cases hj : keyNorm j = keyNorm p.1
    · have hn : hashLookup fs j = none := hashLookup_none_of_not_mem (hj ▸ hp)
      have hb : (keyNorm j == keyNorm p.1) = true := by simp [hj]
      rw [hn]
      simp [hashLookup, List.lookup, hb]
    · have hb : (keyNorm j == keyNorm p.1) = false := by simp [hj]
      have e : hashLookup (p :: fs) j = hashLookup fs j := by simp [hashLookup, List.lookup, hb]
      rw [e]
      cases hashLookup fs j <;> simp [hashLookup, List.lookup, hb]

/-- **`merge` の結果を探す**: `es.merge(fs)` の組をキー `j` で探すと、`fs` にあればその値、なければ `es` の値
（`fs` は Hash の組の列で、キーに重なりがない）。 -/
theorem hashLookup_merge (es fs : List (Value × Value)) (hd : NormNodup fs) (j : Value) :
    hashLookup (hashMergeAll es [fs]) j = (hashLookup fs j).or (hashLookup es j) := by
  simp [hashMergeAll, hashLookup_foldl_insert, hashLookup_reverse hd]

instance instEnumBuiltinHashMerge : EnumBuiltin "Hash" "merge" false := ⟨by decide, by decide⟩
instance instEnumBuiltinHashValuesAt : EnumBuiltin "Hash" "values_at" false := ⟨by decide, by decide⟩
instance instEnumBuiltinHashKey : EnumBuiltin "Hash" "key" false := ⟨by decide, by decide⟩

section Send
variable {st : St} {a b : Nat} {es fs : List (Value × Value)} {d d2 : Value} {n n2 : Nat}

/-- `h.merge(g)` は、`h` の組に `g` の組を足した新しい Hash をヒープの末尾に置く（既定値は `h` のもの）。どちらのキーにも
Array・Set・Hash・Struct・Data と、`hash`・`eql?` を定義したクラスのオブジェクトがないこと（`hke`・`hkf`。`formKey`。これらは `hashMergeR` が探す。
docs/decisions/2026-12-20-array-keys.md・2026-12-24-value-object-keys.md）。 -/
theorem hashSendO_merge (ha : hashGet st.heap a = some (es, d, n)) (hb : hashGet st.heap b = some (fs, d2, n2))
    (he : hasNaNKey es = false) (hf : hasNaNKey fs = false)
    (hke : es.any (fun p => formKey st.heap p.1) = false) (hkf : fs.any (fun p => formKey st.heap p.1) = false) :
    hashSendO a "merge" [.ref "Hash" b] st = allocO "Hash" (.hash (hashMergeAll es [fs]) d 0) st := by
  have hr : hashMergeR st.heap es [fs] = some (hashMergeAll es [fs], []) := by simp [hashMergeR, hke, hkf]
  simp [hashSendO, hashSendMore, hashArgs, strDeref, ha, hb, he, hf, hr, allocO]

/-- 書き換えできる String でない値は `strDeref` で変わらない。 -/
theorem strDeref_of_not_strRef (h : Heap) {k : Value} (hk : k.isStrRef = false) : strDeref h k = k := by
  simp [strDeref, hk]

/-- Float でない `hashKeyOk` のキーは、書き換えできる String でなく、どの表でも探してよい。 -/
theorem hashKeyOk_notFloat {k : Value} (hok : hashKeyOk k = true) (hfl : isFloatV k = false) :
    k.isStrRef = false ∧ ∀ es, hashKeyIn es k = true := by
  cases k <;> simp_all [hashKeyOk, isFloatV, Value.isStrRef, hashKeyIn, hashKeyLike, isNaNKey]

/-- `h.values_at(k, ...)` は、Float でないキーごとに値（なければ既定値）を並べた新しい配列。 -/
theorem hashSendO_values_at (ha : hashGet st.heap a = some (es, d, n)) (ks : List Value)
    (hk : ∀ k ∈ ks, hashKeyOk k = true ∧ isFloatV k = false) :
    hashSendO a "values_at" ks st = allocO "Array" (.arr (ks.map (fun k => (hashLookup es k).getD d))) st := by
  have hm : ∀ ks : List Value, (∀ k ∈ ks, hashKeyOk k = true ∧ isFloatV k = false) →
      ks.mapM (fun k => hashFind es (strDeref st.heap k)) = some (ks.map (fun k => hashLookup es k)) := by
    intro ks hk
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      obtain ⟨hok, hfl⟩ := hk k List.mem_cons_self
      obtain ⟨hr, hin⟩ := hashKeyOk_notFloat hok hfl
      have e := ih (fun x hx => hk x (List.mem_cons_of_mem _ hx))
      rw [List.mapM_cons, e]
      simp [strDeref_of_not_strRef _ hr, hashFind, hin]
  rcases ks with _ | ⟨k, r⟩
  · simp [hashSendO, hashSendCore, ha, hashSendMore]
  · obtain ⟨hok, hfl⟩ := hk k List.mem_cons_self
    have hd := strDeref_of_not_strRef st.heap (hashKeyOk_notFloat hok hfl).1
    have hr := hm r (fun x hx => hk x (List.mem_cons_of_mem _ hx))
    obtain ⟨_, hin⟩ := hashKeyOk_notFloat hok hfl
    have hf : hashFind es k = some (hashLookup es k) := by simp [hashFind, hin]
    simp [hashSendO, hashSendCore, ha, hd, hashSendMore, hr, hf, List.map_map, Function.comp_def]

/-- `h.key(x)` は、値が `x` と `==` で等しい最初の組のキー（なければ nil。書き換えできる String の x は中身で比べる）。 -/
theorem hashSendO_key (ha : hashGet st.heap a = some (es, d, n)) (x : Value) (r : Option (Value × Value))
    (hr : hashFindValue st.heap (strDeref st.heap x) es = .ok r) :
    hashSendO a "key" [x] st = (.ok ((r.map (·.1)).getD .nil), st) := by
  simp [hashSendO, hashSendMore, ha, hr]

end Send

end SpinelSem
