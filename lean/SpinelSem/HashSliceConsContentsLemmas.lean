import SpinelSem.HashSliceConsWiRevLemmas

/-!
# Hash の `each_slice`・`each_cons` の区切り・窓の中身（組）を読む

docs/decisions/2026-12-08-hash-slice-cons-contents.md。`hash_slice_wi_reverse_each_stopsE`・`hash_cons_wi_reverse_each_stopsE` が
ブロックに渡す区切り・窓は `assocSliceR`・`assocConsR` で、`t` 番目は Hash の組を写した配列 `[k, v]`（`assocR`）。利用者のブロックが
`s[t][0]`・`s[t][1]` で組のキーや値を読むときに使う形に言い直す。

- `assocSliceR_at`・`assocConsR_at`: 区切り・窓の配列の `t` 番目（`arrIndex`）は、`es` の `j * n + t` 番目（窓は `j + t` 番目）の
  組を中身に持つ配列
- `arrIndex_pair_zero`・`arrIndex_pair_one`: 組の配列 `[k, v]` の 0 番目と 1 番目
- `tailSum`: 後ろから `c` 個の和 `f (S - c) + … + f (S - 1)`（`reverse_each` で後ろから足していく和）
-/

namespace SpinelSem

/-- **後ろから `c` 個の和**: `f (S - c) + … + f (S - 1)`。`reverse_each` で後ろから順に足すと、`c` 回目のあとの和がこれになる。 -/
def tailSum (f : Nat → Int) (S : Nat) : Nat → Int
  | 0 => 0
  | c + 1 => f (S - 1 - c) + tailSum f S c

theorem tailSum_zero (f : Nat → Int) (S : Nat) : tailSum f S 0 = 0 := rfl

theorem tailSum_succ (f : Nat → Int) (S c : Nat) : tailSum f S (c + 1) = f (S - 1 - c) + tailSum f S c := rfl

theorem arrIndex_pair_zero (a b : Value) : arrIndex [a, b] 0 = a := by
  simp [arrIndex, normIndex]

theorem arrIndex_pair_one (a b : Value) : arrIndex [a, b] 1 = b := by
  simp [arrIndex, normIndex]

/-- **区切りの `t` 番目の組**: `assocSliceR` の `j` 番目の区切り `v` は配列 `q` で、`t` 番目（`t` は区切りの長さより前）は番地 `p` の
配列で、中身は `es` の `j * n + t` 番目の組 `[k, v]`。 -/
theorem assocSliceR_at {es : List (Value × Value)} {n L0 j : Nat} {H : Heap} {v : Value}
    (hr : assocSliceR es n L0 j H v) {t : Nat} (ht : t < min n (es.length - j * n)) :
    ∃ q ps p, v = .ref "Array" q ∧ arrGet H q = some ps ∧ arrIndex ps t = .ref "Array" p ∧
      ∃ hjt : j * n + t < es.length, arrGet H p = some [es[j * n + t].1, es[j * n + t].2] := by
  obtain ⟨q, ps, hv, -, hg, hl, hp⟩ := hr
  have htl : t < ps.length := by rw [hl]; exact ht
  obtain ⟨p, kv, he, hv', -, hg'⟩ := hp t htl
  have hjt : j * n + t < es.length := by
    have := List.getElem?_eq_some_iff.1 he
    exact this.1
  have hkv : kv = es[j * n + t] := by
    rw [List.getElem?_eq_getElem hjt] at he
    exact (Option.some.inj he).symm
  subst hkv
  exact ⟨q, ps, p, hv, hg, by rw [arrIndex_of_lt ps htl]; exact hv', hjt, hg'⟩

/-- **窓の `t` 番目の組**: `assocConsR` の `j` 番目の窓 `v` は配列 `q` で、`t` 番目（`t < n`）は番地 `p` の配列で、中身は `es` の
`j + t` 番目の組 `[k, v]`。 -/
theorem assocConsR_at {es : List (Value × Value)} {n L0 j : Nat} {H : Heap} {v : Value}
    (hr : assocConsR es n L0 j H v) {t : Nat} (ht : t < n) :
    ∃ q ps p, v = .ref "Array" q ∧ arrGet H q = some ps ∧ arrIndex ps t = .ref "Array" p ∧
      ∃ hjt : j + t < es.length, arrGet H p = some [es[j + t].1, es[j + t].2] := by
  obtain ⟨q, ps, hv, -, hg, hl, hp⟩ := hr
  have htl : t < ps.length := by rw [hl]; exact ht
  obtain ⟨p, kv, he, hv', -, hg'⟩ := hp t htl
  have hjt : j + t < es.length := (List.getElem?_eq_some_iff.1 he).1
  have hkv : kv = es[j + t] := by
    rw [List.getElem?_eq_getElem hjt] at he
    exact (Option.some.inj he).symm
  subst hkv
  exact ⟨q, ps, p, hv, hg, by rw [arrIndex_of_lt ps htl]; exact hv', hjt, hg'⟩

end SpinelSem
