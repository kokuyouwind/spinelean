import SpinelSem.HashSliceConsWiRevLemmas

/-!
# ブロックが受け手の Hash を書き換えてよい `each_slice`

docs/decisions/2026-12-10-hash-slice-mut.md。Hash の `each_slice(n)` は Enumerable の本体で、区切りを組み立てるブロックを Hash の
`%each_assoc` に渡す。`%each_assoc` は組をその都度読むので、利用者のブロックがまだ読んでいない組の値を書き換えると、書き換えた値が
後の区切りに入る。読む組の列 `F` は利用者のブロックの不変条件 `J` で言う（`hash_each_cons_mut` の `each_slice` 版）。

満ちていない最後の区切りは、`each` が終わって「動いている `each` の数」を戻してから渡る（CRuby の `enum_each_slice` も `each` の後で
渡す）。なのでその区切りのブロックは受け手の Hash に新しいキーを足してよい（RuntimeError にならない）。最後の区切りのブロックには、
`J` が成り立つ状態の数を1つ戻した状態を渡す（`hYl`）。

- `hash_each_slice_mut`: 区切りの大きさを受け手の数で抑える前の引数 `N` と、抑えたあとの `n` で言う形。最後の区切りのブロックが
  `break`・例外で抜けたときの性質を別に言う一般形 `hash_each_slice_mutL`（`HashSliceConsWiRevLemmas.lean`。
  `hash_each_slice_stopsETXI_lim` をその系にするため前に置いた）の、`Ql` を `Q` にした系
  （docs/decisions/2026-12-10-hash-slice-full-add.md）
-/

namespace SpinelSem

/-- **ブロックが受け手の値を書き換えてよい Hash の `each_slice(N) { ... }`**: 番地 `a` の Hash（呼んだときの組の列 `es`）の
`each_slice(N)`（`0 < N < 2^62`）は、区切りの大きさを `n`（組の数が `N` より少なければその数、ほかは `N`）にして、読む組の列 `F` を
`n` 個ずつに区切った、呼び出しの前のヒープ `h` より後ろの新しい配列を順に渡す（`assocSliceR F n h.length`）。`F` は利用者のブロックの
不変条件 `J` で決まる: `j` 個の区切りを渡したあと（`j = i / n`）の Hash の `i` 番目の組は `F[i]`（`hread`）で、組の数は呼んだときと同じ。
`J 0` は回し始めた（`each` の数を1つ増やした）状態で言う。満ちた区切り（`j < F.length / n`）は回している最中に渡す（`hY`）。
満ちていない最後の区切りは、`J (F.length / n)` が成り立つ状態の `each` の数を1つ戻した状態で渡す（`hYl`）。ブロックは成功して進むか、
`break` か例外で抜けてよい。利用者のブロックは呼び出しの後に作った番地を書き換えない（受け手の Hash は書き換えてよい）。
終わった状態は、割り切れるときは `J (F.length / n)` が成り立つ状態の数を1つ戻したもの、割り切れないときは最後の区切りのブロックが
`J (F.length / n + 1)` を成り立たせた状態。 -/
theorem hash_each_slice_mut {W : Nat → Prop} {ms : Methods} {k n N a : Nat} {es F : List (Value × Value)} {d : Value}
    {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_slice&") (hN : 0 < N) (hN' : N < 2 ^ 62)
    (hnN : n = if 0 < es.length ∧ es.length < N then es.length else N) (hfuel : F.length < c.fuel)
    (hlen : es.length = F.length) (hal : a < h.length) (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hst : HeapUpd W h st.heap) (hh : hashGet st.heap a = some (es, d, m))
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 { st with heap := st.heap.set a (.hash es d (m + 1)) })
    (hread : ∀ i (hi : i < F.length) s, J (i / n) s →
      ∃ es' d' m', hashGet s.heap a = some (es', d', m') ∧ es'.length = F.length ∧ es'[i]? = some F[i])
    (hY : ∀ j (_ : j < F.length / n) s v, J j s → HeapUpd (fun j => W j ∨ j = a) h s.heap →
      assocSliceR F n h.length j s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E }))
    (hYl : 0 < F.length % n → ∀ s v, J (F.length / n) s → HeapUpd (fun j => W j ∨ j = a) h s.heap →
      assocSliceR F n h.length (F.length / n) (hashIterSet (· - 1) a s).heap v →
      (∃ v' s', Y [v] (hashIterSet (· - 1) a s) = (.ok v', s') ∧ s'.env = s.env ∧ J (F.length / n + 1) s') ∨
      (∃ d w s', Y [v] (hashIterSet (· - 1) a s) = (.error (.brkOut d w), s') ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] (hashIterSet (· - 1) a s) = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 3) (blockName "Hash#each_slice") [.ref "Hash" a, .int N] { c with blk := some Y } st = (r, s') ∧
      ((∃ v' s1, r = .ok v' ∧ s'.env = st.env ∧
          (F.length % n = 0 → J (F.length / n) s1 ∧ s' = { hashIterSet (· - 1) a s1 with env := st.env }) ∧
          (0 < F.length % n → J (F.length / n + 1) s1 ∧ s' = { s1 with env := st.env })) ∨
       (∃ e s1, r = .error e ∧ Q e s1 ∧ (s' = hashIterSet (· - 1) a s1 ∨ s' = s1))) := by
  obtain ⟨r, s', hrun, hc⟩ := hash_each_slice_mutL hms hN hN' hnN hfuel hlen hal hWt Y st J Q Q hst hh hJe hJh hJ0 hread hY hYl
  exact ⟨r, s', hrun, hc.imp id fun h => h.elim (fun ⟨e, s1, h1, h2, h3⟩ => ⟨e, s1, h1, h2, .inl h3⟩)
    (fun ⟨e, s1, h1, h2, h3⟩ => ⟨e, s1, h1, h2, .inr h3⟩)⟩

end SpinelSem
