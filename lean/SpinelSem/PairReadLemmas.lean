import SpinelSem.HashSliceConsWiRevLemmas

/-!
# 区切り・窓を組の列として読み直す

docs/decisions/2026-12-11-pair-read.md。Hash の `each_slice`・`each_cons` の区切り・窓（`assocSliceR`・`assocConsR`）は、ヒープの
配列の番地と「`t` 番目は組の列の何番目か」で言う関係で、`find` が返した区切りの中身を言うには番地をたどる必要があった。ここでは
値をヒープからたどって組の列に読み戻す関数 `readPairs` を定め、区切り・窓がちょうど組の列の一続きの部分（`drop`・`take`）に
読み戻せることを示す。

- `readPair`・`readPairs`: 組の配列 `[k, v]`、その配列を並べた配列を、ヒープから組・組の列に読み戻す（読めない形は `none`）
- `assocR_readPair`・`assocSliceR_readPairs`・`assocConsR_readPairs`: 組・区切り・窓の読み戻し
- `range'_map_drop_take`: 番号の列を写した列の一続きの部分（`keyed` の部分を言い直すのに使う）
-/

namespace SpinelSem

/-- **組の配列を読み戻す**: 値が配列の番地で、その配列がちょうど2つの要素 `[k, v]` なら組 `(k, v)`。ほかは `none`。 -/
def readPair (H : Heap) : Value → Option (Value × Value)
  | .ref "Array" p =>
    match arrGet H p with
    | some [k, v] => some (k, v)
    | _ => none
  | _ => none

/-- **組の配列を並べた配列を読み戻す**: 値が配列の番地で、要素のどれもが組の配列なら、その組の列。ほかは `none`。 -/
def readPairs (H : Heap) : Value → Option (List (Value × Value))
  | .ref "Array" q => (arrGet H q).bind (·.mapM (readPair H))
  | _ => none

/-- 要素ごとに `f` が `some` を返せば、`mapM f` はその列を返す。 -/
theorem mapM_some_of_getElem {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β) (hl : xs.length = ys.length),
      (∀ t (ht : t < xs.length), f xs[t] = some (ys[t]'(hl ▸ ht))) → xs.mapM f = some ys
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | x :: xs, y :: ys, hl, h => by
    have h0 : f x = some y := h 0 (by simp)
    have hs : xs.mapM f = some ys :=
      mapM_some_of_getElem f xs ys (by simpa using hl) (fun t ht => h (t + 1) (by simpa using ht))
    simp [List.mapM_cons, h0, hs]

/-- **組を読み戻す**: `assocR es L0 k` の値は、`es` の `k` 番目の組に読み戻せる。 -/
theorem assocR_readPair {es : List (Value × Value)} {L0 k : Nat} {H : Heap} {v : Value} (hr : assocR es L0 k H v) :
    readPair H v = es[k]? := by
  obtain ⟨p, kv, he, rfl, -, hg⟩ := hr
  simp [readPair, hg, he]

/-- **区切りを読み戻す**: `assocSliceR es n L0` の `j` 番目の区切りは、`es` の `j * n` 番目からの（多くて）`n` 個の組の列に
読み戻せる。 -/
theorem assocSliceR_readPairs {es : List (Value × Value)} {n L0 j : Nat} {H : Heap} {v : Value}
    (hr : assocSliceR es n L0 j H v) : readPairs H v = some ((es.drop (j * n)).take n) := by
  obtain ⟨q, ps, rfl, -, hg, hl, hp⟩ := hr
  simp only [readPairs, hg, Option.bind_some]
  refine mapM_some_of_getElem _ ps _ (by simp [hl]) (fun t ht => ?_)
  rw [assocR_readPair (hp t ht)]
  have : j * n + t < es.length := by rw [hl] at ht; omega
  simp [List.getElem?_eq_getElem this]

/-- **窓を読み戻す**: `assocConsR es n L0` の `j` 番目の窓は、`es` の `j` 番目からの `n` 個の組の列に読み戻せる（窓があれば
`j + n` は組の数を越えない）。 -/
theorem assocConsR_readPairs {es : List (Value × Value)} {n L0 j : Nat} {H : Heap} {v : Value}
    (hr : assocConsR es n L0 j H v) : readPairs H v = some ((es.drop j).take n) := by
  obtain ⟨q, ps, rfl, -, hg, hl, hp⟩ := hr
  simp only [readPairs, hg, Option.bind_some]
  have hle : n = 0 ∨ j + n ≤ es.length := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact .inl h0
    · obtain ⟨p, kv, he, -⟩ := hp (n - 1) (by omega)
      have := (List.getElem?_eq_some_iff.1 he).1
      exact .inr (by omega)
  refine mapM_some_of_getElem _ ps _ (by simp [hl]; omega) (fun t ht => ?_)
  rw [assocR_readPair (hp t ht)]
  have : j + t < es.length := by rw [hl] at ht; omega
  simp [List.getElem?_eq_getElem this]

/-- **番号の列を写した列の一続きの部分**: `s, s + 1, …` を写した列の `i` 番目からの（多くて）`n` 個は、`s + i` から始まる
`min n (L - i)` 個を写した列。 -/
theorem range'_map_drop_take {β : Type} (f : Nat → β) (s L i n : Nat) :
    (((List.range' s L).map f).drop i).take n = (List.range' (s + i) (min n (L - i))).map f := by
  apply List.ext_getElem
  · simp
  · intro t h1 h2
    simp only [List.length_take, List.length_drop, List.length_map, List.length_range'] at h1
    simp [List.getElem_range', Nat.add_assoc]

end SpinelSem
