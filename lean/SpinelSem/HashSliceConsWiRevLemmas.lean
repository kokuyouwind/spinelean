import SpinelSem.EnumrCallLemmas
import SpinelSem.ArrConsEnumrLemmas
import SpinelSem.HashEnumRevLemmas

/-!
# Hash から直接作った `each_slice`・`each_cons` の Enumerator と、その `with_index(o).reverse_each`

docs/decisions/2026-12-08-hash-slice-cons-wi-rev.md。`h.each_slice(k)`・`h.each_cons(k)`（ブロックなし）は、Hash とメソッドの名前と
`k` を覚えた Enumerator になる。その `%each_pack` は Hash の `each_slice`・`each_cons` を呼び、どちらも Enumerable の本体で、区切りや窓を
組み立てるブロックを Hash の `%each_assoc` に渡す。`%each_assoc` は組ごとに新しい配列 `[k, v]` を作って渡し、回しているあいだだけ
Hash の「動いている `each` の数」を書き換える（`ChunkStopsET` の `T`）。

区切り・窓に入る値は前もって決まった列ではなく、そのときのヒープの組の配列なので、受けた値の列 `zs` を不変条件の中で存在で持ち、
その値が指す組の配列の中身を `AssocTrack` で追う。区切り・窓を組み立てるブロックの補題（`slice_blk_runEQH`・`cons_blk_runEFH`）は、
値の列 `ys` を `zs ++ [v]`（それまでに受けた値と今の値）にして使う。補題が言う「利用者のブロックに渡すときのヒープは、受けたときの
ヒープから組み立てかけの配列とヒープの末尾だけを書き換えたもの」から、前に受けた組の配列が変わっていないことが従う。

- `assocSliceR`・`assocConsR`: `j` 番目の区切り・窓は番地 `L0` 以上の配列で、その `t` 番目は `assocR`（組の配列）
- `slice_blk_stepBH`・`cons_blk_stepBH`: 組み込みの `each` が呼ぶ形の1回ぶん（`slice_blk_stepB`・`cons_blk_stepB` の、ヒープの関係を
  受け渡す形）
- `hash_each_slice_stopsETB`・`hash_each_cons_stopsETB`: Hash の `each_slice(n) { ... }`・`each_cons(n) { ... }`。`break` で抜けたあとも
  Hash の番地が戻る（`ChunkStopsETB`。docs/decisions/2026-12-09-hash-break-restore.md）。`B` のない `*_stopsET` はその系
- `hash_slice_enumr_chunkStopsETB`・`hash_cons_enumr_chunkStopsETB`: その Enumerator の `%each_pack`（`chunkStopsETB_layer`）。
  `B` のない `*_chunkStopsET` はその系
- `hash_each_slice_stopsETX`・`hash_each_cons_stopsETX`・`hash_slice_enumr_chunkStopsETX`・`hash_cons_enumr_chunkStopsETX`: 例外で
  抜けたあとも Hash の番地が戻る形（`ChunkStopsETX`。docs/decisions/2026-12-09-pred-exc-restore.md）。`*ETB` 版はその `X` が偽の系
- `HashHas`・`hash_each_slice_stopsETXH`・`hash_each_cons_stopsETXH`: 区切り・窓を渡すときに、受け手の Hash の組と既定値も
  変わっていないことを約束に足した形（docs/decisions/2026-12-10-hash-slice-cons-lookup-push.md）。`*_stopsETX` はその系（`chunkStopsETX_mono_R`）、
  `*_stopsETH` は `B`・`X` が偽の形
- `HashIterAt`・`hash_each_slice_stopsETXI`・`hash_each_cons_stopsETXI`: さらに、渡すときに Hash が回っている最中（数が 0 でない）かを
  足した形（docs/decisions/2026-12-10-hash-slice-cons-inner-add.md）。`*_stopsETXH` はその系
- `hash_slice_enumr_chunkStopsETXH`・`hash_cons_enumr_chunkStopsETXH`: その Enumerator の `%each_pack` の同じ形
  （docs/decisions/2026-12-10-hash-has-enumr.md）。`*_chunkStopsETX` はその系、`*_chunkStopsETH` は `B`・`X` が偽の形
- `hash_slice_wi_reverse_each_stopsE`・`hash_cons_wi_reverse_each_stopsE`: `with_index(o).reverse_each { ... }`
- `hash_each_cons_mut`: 利用者のブロックが受け手の Hash の既にあるキーの値を書き換えてよい `each_cons(n) { ... }`。読む組の列 `F` は
  利用者のブロックの不変条件が決める（docs/decisions/2026-12-10-hash-cons-rewrite.md）。`hash_each_cons_stopsETXI` は、Hash を
  書き換えない場合としてこれから出す
- `hash_each_slice_mutL`: 同じく受け手の Hash を書き換えてよい `each_slice(N) { ... }`。満ちていない最後の区切りは「動いている `each` の数」を
  戻してから渡す（docs/decisions/2026-12-10-hash-slice-mut.md）。最後の区切りのブロックが `break`・例外で抜けたときの性質は別の `Ql` で
  言う（docs/decisions/2026-12-10-hash-slice-full-add.md）。`hash_each_slice_stopsETXI_lim` は、Hash を書き換えない場合としてこれから出す
-/

namespace SpinelSem

/-! ## 組み込みの `each` が呼ぶ形の1回ぶん（ヒープの関係を受け渡す形） -/

/-- **区切りを組み立てるブロックの1回ぶん（ヒープの関係を受け渡す形）**: `slice_blk_stepB` の、`slice_blk_runEQH` の前提と結論の
ヒープの関係をそのまま受け渡す形。 -/
theorem slice_blk_stepBH {W Wu Wi Wq : Nat → Prop} {ms : Methods} {k n : Nat} {sv : Value} {c : Ctx} {Y : Blk} {h : Heap}
    {ys : List Value} {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n)
    (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWq : ∀ j, Wq j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (i : Nat) (hi : i < ys.length) (s : St) (hs : SliceInvV J ys n sv Wq i { s with frames := s.env :: s.frames })
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wq j)
    (hY : ∀ j, j < sliceLen ys.length n → ∀ s1 v, J j s1 → HeapUpd W h s1.heap →
      eachSliceR ys n j s1.heap v → (∃ q, v = .ref "Array" q ∧ Wq q) →
      HeapUpd (fun j => List.lookup "%r" s.env = some (.ref "Array" j) ∨ s.heap.length ≤ j) s.heap s1.heap →
      j * n + n ≤ i + 1 →
      (∃ v' s', Y [v] s1 = (.ok v', s') ∧ s'.env = s1.env ∧ HeapUpd Wu s1.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s1 = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s1 = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    (∃ v' s', blockO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2))
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.ok v', s') ∧
        HeapUpd (fun j => Wu j ∨ List.lookup "%r" s.env = some (.ref "Array" j) ∨ s.heap.length ≤ j) s.heap s'.heap ∧
        SliceInvV J ys n sv Wq (i + 1) { s' with frames := s'.env :: s'.frames }) ∨
    (∃ d w s', blockO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2))
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
    (∃ cl m rv s', blockO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2))
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E }) := by
  have hrun := slice_blk_runEQH (ms := ms) (k := k) (c := c) (Q := Q) (Fl := Fl) hn hWin hWq hJe hJh i hi _ hs hu hfresh
    s.env s.frames rfl (fun j hj s1 v hJ hu hR hq hrel hfull _ => hY j hj s1 v hJ hu hR hq hrel hfull)
  have hb : bindParams s.env [enumX] [ys[i]] = s.env.set "%x" ys[i] := by simp [bindParams, enumX]
  simp only [blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ite_true, hb]
  rcases hrun with ⟨v', s', h1, h2, h3, -⟩ | ⟨d, w, s', h1, h2, h3⟩ | ⟨cl, m, rv, s', h1, h2⟩
  · left
    refine ⟨v', { s' with env := restoreVars s.env [enumX, enumY, cmpVar] s'.env }, by rw [h1]; rfl, h2, ?_⟩
    obtain ⟨E, F, rest⟩ := h3
    exact ⟨E, F, rest⟩
  · right; left
    exact ⟨d, w, { s' with env := restoreVars s.env [enumX, enumY, cmpVar] s'.env }, by rw [h1]; rfl, h2,
      fun E => by simpa using h3 E⟩
  · right; right
    exact ⟨cl, m, rv, { s' with env := restoreVars s.env [enumX, enumY, cmpVar] s'.env }, by rw [h1]; rfl,
      fun E => by simpa using h2 E⟩

/-- **窓を組み立てるブロックの1回ぶん（ヒープの関係を受け渡す形）**: `cons_blk_stepB` の、`cons_blk_runEFH` の前提と結論の
ヒープの関係をそのまま受け渡す形。 -/
theorem cons_blk_stepBH {W Wu Wi Wq : Nat → Prop} {ms : Methods} {n : Nat} {sv : Value} {k : Nat} {c : Ctx} {Y : Blk} {h : Heap}
    {ys : List Value} {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : ys.length < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j) (hWu : ∀ j, Wu j → W j) (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWqi : ∀ j, Wq j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (i : Nat) (hi : i < ys.length) (s : St) (hs : ConsInvV J ys n sv h Wq i { s with frames := s.env :: s.frames })
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wq j)
    (hY : ∀ j, j < ys.length + 1 - n → ∀ s1 v, J j s1 → HeapUpd W h s1.heap →
      eachConsR ys n j s1.heap v → (∃ q, v = .ref "Array" q ∧ h.length ≤ q) →
      HeapUpd (fun j => List.lookup "%r" s.env = some (.ref "Array" j) ∨ s.heap.length ≤ j) s.heap s1.heap →
      (∃ v' s', Y [v] s1 = (.ok v', s') ∧ s'.env = s1.env ∧ HeapUpd Wu s1.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s1 = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s1 = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    (∃ v' s', blockO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.ok v', s') ∧
        HeapUpd (fun j => Wu j ∨ List.lookup "%r" s.env = some (.ref "Array" j) ∨ s.heap.length ≤ j) s.heap s'.heap ∧
        ConsInvV J ys n sv h Wq (i + 1) { s' with frames := s'.env :: s'.frames }) ∨
    (∃ d w s', blockO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
    (∃ cl m rv s', blockO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E }) := by
  have hrun := cons_blk_runEFH (ms := ms) (k := k) (Q := Q) (Fl := Fl) hn hn' hfuel hWt hWu hWin hWqi hJe hJh i hi _ hs hu hfresh
    s.env s.frames rfl hY
  have hb : bindParams s.env [enumX] [ys[i]] = s.env.set "%x" ys[i] := by simp [bindParams, enumX]
  simp only [blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ite_true, hb]
  rcases hrun with ⟨v', s', h1, h2, h3⟩ | ⟨d, w, s', h1, h2, h3⟩ | ⟨cl, m, rv, s', h1, h2⟩
  · left
    refine ⟨v', { s' with env := restoreVars s.env [enumX, enumY, cmpVar] s'.env }, by rw [h1]; rfl, h2, ?_⟩
    simpa using h3.env (restoreVars s.env [enumX, enumY, cmpVar] s'.env)
  · right; left
    exact ⟨d, w, { s' with env := restoreVars s.env [enumX, enumY, cmpVar] s'.env }, by rw [h1]; rfl, h2,
      fun E => by simpa using h3 E⟩
  · right; right
    exact ⟨cl, m, rv, { s' with env := restoreVars s.env [enumX, enumY, cmpVar] s'.env }, by rw [h1]; rfl,
      fun E => by simpa using h2 E⟩

/-! ## 受けた組の配列を追う -/

/-- **受けた組の配列**: 受けた値の列 `zs` の `t` 番目は、番地 `L0` 以上の配列で中身は `es` の `t` 番目の組（`assocR`）。その番地は
ヒープの長さより前で、組み立てかけの配列（ローカル変数 `E` の `%r`）とは違う。 -/
def AssocTrack (es : List (Value × Value)) (L0 : Nat) (zs : List Value) (E : Env) (H : Heap) : Prop :=
  ∀ t (ht : t < zs.length), assocR es L0 t H zs[t] ∧
    ∀ p, zs[t] = .ref "Array" p → p < H.length ∧ List.lookup "%r" E ≠ some (.ref "Array" p)

theorem assocTrack_nil {es : List (Value × Value)} {L0 : Nat} {E : Env} {H : Heap} : AssocTrack es L0 [] E H :=
  fun _ ht => absurd ht (Nat.not_lt_zero _)

/-- 組の配列と組み立てかけの配列を書き換えないヒープの書き換え（組み立てかけの配列を新しく作り直してもよい）で、`AssocTrack` は崩れない。 -/
theorem AssocTrack.upd {es : List (Value × Value)} {L0 : Nat} {zs : List Value} {E E' : Env} {H H' : Heap} {X : Nat → Prop}
    (ht : AssocTrack es L0 zs E H) (hu : HeapUpd X H H')
    (hX : ∀ p, L0 ≤ p → p < H.length → List.lookup "%r" E ≠ some (.ref "Array" p) → ¬ X p)
    (hE : ∀ p, p < H.length → List.lookup "%r" E' = some (.ref "Array" p) → List.lookup "%r" E = some (.ref "Array" p)) :
    AssocTrack es L0 zs E' H' := by
  intro t htl
  obtain ⟨⟨p, kv, he, hv, hp, hg⟩, hr⟩ := ht t htl
  obtain ⟨hpl, hne⟩ := hr p hv
  refine ⟨⟨p, kv, he, hv, hp, hu.arrGet (hX p hp hpl hne) hg⟩, fun p' hv' => ?_⟩
  rw [hv] at hv'; cases hv'
  exact ⟨Nat.lt_of_lt_of_le hpl hu.1, fun h => hne (hE p hpl h)⟩

/-- 新しく受けた組の配列（ヒープの末尾）を足す。 -/
theorem AssocTrack.snoc {es : List (Value × Value)} {L0 i q : Nat} {zs : List Value} {E : Env} {H : Heap}
    (ht : AssocTrack es L0 zs E H) (hzl : zs.length = i) (hi : i < es.length) (hL0 : L0 ≤ H.length)
    (hr : List.lookup "%r" E = some (.ref "Array" q)) (hq : q < H.length) :
    AssocTrack es L0 (zs ++ [.ref "Array" H.length]) E (H ++ [.arr [es[i].1, es[i].2]]) := by
  intro t htl
  simp only [List.length_append, List.length_singleton] at htl
  by_cases hlt : t < zs.length
  · rw [List.getElem_append_left hlt]
    exact (ht.upd (X := fun _ => False) (HeapUpd.append _ _ _) (fun _ _ _ _ h => h) (fun _ _ h => h)) t hlt
  · have hte : t = zs.length := by omega
    subst hte
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_singleton]
    refine ⟨⟨H.length, es[i], by rw [hzl]; exact List.getElem?_eq_getElem hi, rfl, hL0, by simp [arrGet]⟩, fun p hp => ?_⟩
    cases hp
    refine ⟨by simp, fun h => ?_⟩
    rw [hr] at h; cases h; omega

/-! ## 区切り・窓の値の関係 -/

/-- **Hash の `each_slice(n)` の `j` 番目の区切り**: 番地 `L0` 以上の配列で、要素の数は `min n (組の数 - j * n)`、`t` 番目は
`es` の `j * n + t` 番目の組の配列（`assocR`）。 -/
def assocSliceR (es : List (Value × Value)) (n L0 : Nat) : Nat → Heap → Value → Prop :=
  fun j H v => ∃ q ps, v = .ref "Array" q ∧ L0 ≤ q ∧ arrGet H q = some ps ∧ ps.length = min n (es.length - j * n) ∧
    ∀ t (ht : t < ps.length), assocR es L0 (j * n + t) H ps[t]

/-- **Hash の `each_cons(n)` の `j` 番目の窓**: 番地 `L0` 以上の配列で、要素の数は `n`、`t` 番目は `es` の `j + t` 番目の組の配列。 -/
def assocConsR (es : List (Value × Value)) (n L0 : Nat) : Nat → Heap → Value → Prop :=
  fun j H v => ∃ q ps, v = .ref "Array" q ∧ L0 ≤ q ∧ arrGet H q = some ps ∧ ps.length = n ∧
    ∀ t (ht : t < ps.length), assocR es L0 (j + t) H ps[t]

theorem assocSliceR_mono {es : List (Value × Value)} {n L0 : Nat} : RMono (assocSliceR es n L0) := by
  intro j H t v ⟨q, ps, hv, hq, hg, hl, hp⟩
  exact ⟨q, ps, hv, hq, arrGet_append_list hg t, hl, fun i hi => by
    obtain ⟨p, kv, he, hv', hp', hg'⟩ := hp i hi
    exact ⟨p, kv, he, hv', hp', arrGet_append_list hg' t⟩⟩

theorem assocConsR_mono {es : List (Value × Value)} {n L0 : Nat} : RMono (assocConsR es n L0) := by
  intro j H t v ⟨q, ps, hv, hq, hg, hl, hp⟩
  exact ⟨q, ps, hv, hq, arrGet_append_list hg t, hl, fun i hi => by
    obtain ⟨p, kv, he, hv', hp', hg'⟩ := hp i hi
    exact ⟨p, kv, he, hv', hp', arrGet_append_list hg' t⟩⟩

/-- 番地 `L0` より前だけの書き換えで、`assocSliceR` は崩れない。 -/
theorem assocSliceR_stab {X : Nat → Prop} {es : List (Value × Value)} {n L0 j : Nat} {H H' : Heap} {v : Value}
    (hX : ∀ p, X p → p < L0) (hr : assocSliceR es n L0 j H v) (hu : HeapUpd X H H') : assocSliceR es n L0 j H' v := by
  obtain ⟨q, ps, hv, hq, hg, hl, hp⟩ := hr
  exact ⟨q, ps, hv, hq, hu.arrGet (fun h => by have := hX q h; omega) hg, hl, fun i hi =>
    assocR_stab hX (hp i hi) hu⟩

theorem assocConsR_stab {X : Nat → Prop} {es : List (Value × Value)} {n L0 j : Nat} {H H' : Heap} {v : Value}
    (hX : ∀ p, X p → p < L0) (hr : assocConsR es n L0 j H v) (hu : HeapUpd X H H') : assocConsR es n L0 j H' v := by
  obtain ⟨q, ps, hv, hq, hg, hl, hp⟩ := hr
  exact ⟨q, ps, hv, hq, hu.arrGet (fun h => by have := hX q h; omega) hg, hl, fun i hi =>
    assocR_stab hX (hp i hi) hu⟩

/-! ## 不変条件の部品 -/

theorem SliceInvV.append {J : Nat → St → Prop} {ys : List Value} {n : Nat} {sv : Value} {Wq : Nat → Prop} {i : Nat} {s : St}
    (hs : SliceInvV J ys n sv Wq i s) (t2 : Heap) : SliceInvV J ys n sv Wq i { s with heap := s.heap ++ t2 } := by
  obtain ⟨E, F, E2, H1, t, q, hF, h1, h2, h3, h4, h5, h6, h7, hH, hq1, hq2, hg, hi, hJ⟩ := hs
  exact ⟨E, F, E2, H1, t ++ t2, q, hF, h1, h2, h3, h4, h5, h6, h7, by simp [hH], hq1, hq2, arrGet_append_list hg t2, hi, hJ⟩

/-- 受けた値の列に、まだ受けていない値を足しても `SliceInvV` は変わらない（組み立てかけの区切りは先頭 `i` 個しか見ない）。 -/
theorem SliceInvV.snoc {J : Nat → St → Prop} {zs : List Value} {n : Nat} {sv : Value} {Wq : Nat → Prop} {i : Nat} {s : St}
    (hs : SliceInvV J zs n sv Wq i s) (hzl : zs.length = i) (v : Value) : SliceInvV J (zs ++ [v]) n sv Wq i s := by
  obtain ⟨E, F, E2, H1, t, q, hF, h1, h2, h3, h4, h5, h6, h7, hH, hq1, hq2, hg, hi, hJ⟩ := hs
  refine ⟨E, F, E2, H1, t, q, hF, h1, h2, h3, h4, h5, h6, h7, hH, hq1, hq2, ?_, by simp; omega, hJ⟩
  rw [hg]; subst hzl; simp [slicePart]

/-- 組み立てかけの配列の番地が満たす条件 `Wq` を取り替える（今の `%r` の番地が新しい条件を満たせばよい）。 -/
theorem SliceInvV.retarget {J : Nat → St → Prop} {ys : List Value} {n : Nat} {sv : Value} {Wq Wq' : Nat → Prop} {i : Nat}
    {s : St} (hs : SliceInvV J ys n sv Wq i s)
    (hW : ∀ E F q, s.frames = E :: F → List.lookup "%r" E = some (.ref "Array" q) → Wq q → Wq' q) :
    SliceInvV J ys n sv Wq' i s := by
  obtain ⟨E, F, E2, H1, t, q, hF, h1, h2, h3, h4, h5, h6, h7, hH, hq1, hq2, hg, hi, hJ⟩ := hs
  exact ⟨E, F, E2, H1, t, q, hF, h1, h2, h3, h4, h5, h6, h7, hH, hq1, hW E F q hF h1 hq2, hg, hi, hJ⟩

theorem ConsInvV.retarget {J : Nat → St → Prop} {ys : List Value} {n : Nat} {sv : Value} {h : Heap} {Wq Wq' : Nat → Prop}
    {i : Nat} {s : St} (hs : ConsInvV J ys n sv h Wq i s)
    (hW : ∀ E F q, s.frames = E :: F → List.lookup "%r" E = some (.ref "Array" q) → Wq q → Wq' q) :
    ConsInvV J ys n sv h Wq' i s := by
  obtain ⟨E, F, E2, H1, t, q, hF, h1, h2, h3, h4, h5, h6, h7, hH, hq1, hq2, hWq, hg, hi, hJ⟩ := hs
  exact ⟨E, F, E2, H1, t, q, hF, h1, h2, h3, h4, h5, h6, h7, hH, hq1, hq2, hW E F q hF h1 hWq, hg, hi, hJ⟩

theorem ConsInvV.snoc {J : Nat → St → Prop} {zs : List Value} {n : Nat} {sv : Value} {h : Heap} {Wq : Nat → Prop} {i : Nat}
    {s : St} (hs : ConsInvV J zs n sv h Wq i s) (hzl : zs.length = i) (v : Value) : ConsInvV J (zs ++ [v]) n sv h Wq i s := by
  obtain ⟨E, F, E2, H1, t, q, hF, h1, h2, h3, h4, h5, h6, h7, hH, hq1, hq2, hWq, hg, hi, hJ⟩ := hs
  refine ⟨E, F, E2, H1, t, q, hF, h1, h2, h3, h4, h5, h6, h7, hH, hq1, hq2, hWq, ?_, by simp; omega, hJ⟩
  rw [hg]; subst hzl; simp [consPart]

theorem sliceLen_mono {a b n : Nat} (h : a ≤ b) : sliceLen a n ≤ sliceLen b n :=
  Nat.div_le_div_right (by omega)

/-- 回しているあいだ Hash の番地 `a` を書き換えたヒープで、`a` を元のオブジェクトに戻すと、呼び出しの前のヒープ `h` からは `W` の番地
（と `h` より後ろ）だけを書き換えたものになる。 -/
theorem heapUpd_set_back {W : Nat → Prop} {h H : Heap} {a : Nat} {o : HeapObj}
    (hu : HeapUpd (fun j => (W j ∨ j = a) ∨ h.length ≤ j) h H) (ho : h[a]? = some o) : HeapUpd W h (H.set a o) := by
  refine ⟨by simpa using hu.1, fun j hj hw => ?_⟩
  by_cases hja : j = a
  · subst hja
    rw [List.getElem?_set_self (by have := hu.1; omega)]
    exact ho.symm
  · rw [List.getElem?_set_ne (Ne.symm hja)]
    exact hu.2 j hj (fun h => h.elim (fun h => h.elim hw hja) (fun h => by omega))

/-- `assocSliceR` の中身: 受けた値の列 `zs` の `j` 番目の区切りの配列で、区切りの値がどれも `AssocTrack` で追えていれば、
区切りは `assocSliceR`。 -/
theorem assocSliceR_of {es : List (Value × Value)} {n L0 j q : Nat} {zs : List Value} {E : Env} {H : Heap}
    (htr : AssocTrack es L0 zs E H) (hg : arrGet H q = some (sliceAt zs n j)) (hq : L0 ≤ q)
    (hlen : min n (zs.length - j * n) = min n (es.length - j * n)) :
    assocSliceR es n L0 j H (.ref "Array" q) := by
  refine ⟨q, sliceAt zs n j, rfl, hq, hg, by simp [sliceAt, hlen], fun t ht => ?_⟩
  have ht' : j * n + t < zs.length := by simp [sliceAt] at ht; omega
  have heq : (sliceAt zs n j)[t] = zs[j * n + t] := by simp [sliceAt]
  rw [heq]
  exact (htr _ ht').1

/-- `assocConsR` の中身: 受けた値の列 `zs` の `j` 番目からの `n` 個の窓。 -/
theorem assocConsR_of {es : List (Value × Value)} {n L0 j q : Nat} {zs : List Value} {E : Env} {H : Heap}
    (htr : AssocTrack es L0 zs E H) (hg : arrGet H q = some ((zs.drop j).take n)) (hq : L0 ≤ q)
    (hjn : j + n ≤ zs.length) :
    assocConsR es n L0 j H (.ref "Array" q) := by
  refine ⟨q, (zs.drop j).take n, rfl, hq, hg, by simp; omega, fun t ht => ?_⟩
  have ht' : j + t < zs.length := by simp at ht; omega
  have heq : ((zs.drop j).take n)[t] = zs[j + t] := by simp
  rw [heq]
  exact (htr _ ht').1

/-! ## Hash の `each_slice` -/

/-- Hash の `each_slice` の本体（Enumerable の `each_slice` の `self.each` を `self.%each_assoc` にしたもの）。 -/
def hashEachSliceBody : Expr :=
  (enumSizeArgE "each_slice" "invalid slice size" (.ite .blockGiven
    (.seq hashSliceLimitE (.seq (.assign enumR (.arr []))
      (.seq (.sendBlock .self "each" [] [enumX] [enumX, enumY, cmpVar] (.seq (enumPushE enumR (.var enumX))
           (.ite (.binop .eq (.send (.var enumR) "length" []) (.var cmpA))
             (.seq (.yield [.var enumR]) (.assign enumR (.arr []))) .nil)))
         (.seq (.ite (.binop .gt (.send (.var enumR) "length" []) (.int 0)) (.yield [.var enumR]) .nil) .self))))
    (enumrNewE "each_slice" (.var cmpA)))).assocEach

/-- **区切りの大きさを受け手の数で抑える部分**（`hashSliceLimitE`）: `self` が番地 `a` の Hash（組の数 `L`）、`%a` が `N` の環境で、
`%s` に `L` を、`%a` に `n`（`0 < L < N` なら `L`、そうでなければ `N`）を入れる。ヒープ・出力・frames は変えない。 -/
theorem hashSliceLimit_run {call : Callee} {c : Ctx} {E : Env} {out : List String} {H : Heap} {F : List Env} {a N n m : Nat}
    {es : List (Value × Value)} {d : Value}
    (hs : List.lookup "self" E = some (.ref "Hash" a)) (hA : List.lookup "%a" E = some (.int N)) (hh : hashGet H a = some (es, d, m))
    (hnN : n = if 0 < es.length ∧ es.length < N then es.length else N) :
    denote call hashSliceLimitE.assocEach c ⟨E, out, H, F⟩ =
      (.ok (.int n), ⟨(E.set "%s" (.int es.length)).set "%a" (.int n), out, H, F⟩) := by
  have hsz : dispatch call (.ref "Hash" a) "size" [] c ⟨E, out, H, F⟩ = (.ok (.int es.length), ⟨E, out, H, F⟩) := by
    rw [dispatch_hash]; simp [hashSendO, hh]
  simp only [hashSliceLimitE, Expr.assocEach, denote, rubym, RubyM.bind_run, selfVal, evalSelf, selfKey, hs, liftE, bindO_ok,
    denoteArgs_nil]
  rw [hsz]
  simp only [bindO_ok]
  have h1 : (E.set enumS (.int es.length)).lookup enumS = .int es.length := Env.lookup_set_self _ _ _
  have h2 : (E.set enumS (.int es.length)).lookup cmpA = .int N := by
    rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [Env.lookup, cmpA, hA]
  simp only [h1, h2]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
  simp only [liftE, bindO_ok, lit_run (fits_zero' c.mode), h1]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
  simp only [liftE, bindO_ok]
  have h1' : (E.set "%s" (.int es.length)).lookup "%s" = .int es.length := Env.lookup_set_self _ _ _
  have h2' : (E.set "%s" (.int es.length)).lookup "%a" = .int N := h2
  by_cases hc : 0 < es.length ∧ es.length < N
  · have hc1 : (es.length : Int) < N := by omega
    simp only [hc] at hnN
    subst hnN
    simp [hc1, hc.1, Value.truthy, h1', enumS, cmpA]
  · simp only [hc, ↓reduceIte] at hnN
    subst hnN
    by_cases hc1 : (es.length : Int) < n
    · have hc2 : ¬ (0 : Int) < es.length := by omega
      have hc3 : ¬ 0 < es.length := by omega
      simp [hc1, hc3, Value.truthy, h2', enumS, cmpA]
    · simp [hc1, Value.truthy, h2', enumS, cmpA]

theorem builtinEnumTarget_hashEachSliceB :
    builtinEnumTarget? "Hash#each_slice&" =
      some (enumMethod "Hash" "each_slice" [cmpA] [] hashEachSliceBody, true) := by
  kernel_rfl

/-- **回している最中の受け手の Hash**: 番地 `a` の Hash の組と既定値が `es`・`d` で、`busy` なら「動いている `each` の数」が 0 でない
（そのときに新しいキーを足すと RuntimeError になる。`hashIterAddError`）。 -/
def HashIterAt (H : Heap) (a : Nat) (es : List (Value × Value)) (d : Value) (busy : Prop) : Prop :=
  ∃ m, hashGet H a = some (es, d, m) ∧ (busy → m ≠ 0)

theorem HashIterAt.has {H : Heap} {a : Nat} {es : List (Value × Value)} {d : Value} {busy : Prop}
    (h : HashIterAt H a es d busy) : HashHas H a es d :=
  let ⟨m, hm, _⟩ := h; ⟨m, hm⟩

/-- 回している数を変えることと、ローカル変数を取り替えることは入れ替えられる。 -/
theorem hashIterSet_env (f : Nat → Nat) (a : Nat) (s : St) (e : Env) :
    hashIterSet f a { s with env := e } = { hashIterSet f a s with env := e } := by
  unfold hashIterSet
  split <;> simp_all [St.setHeap]

/-- **ブロックが受け手の値を書き換えてよい Hash の `each_slice(N) { ... }`**: 番地 `a` の Hash（呼んだときの組の列 `es`）の
`each_slice(N)`（`0 < N < 2^62`）は、区切りの大きさを `n`（組の数が `N` より少なければその数、ほかは `N`）にして、読む組の列 `F` を
`n` 個ずつに区切った、呼び出しの前のヒープ `h` より後ろの新しい配列を順に渡す（`assocSliceR F n h.length`）。`F` は利用者のブロックの
不変条件 `J` で決まる: `j` 個の区切りを渡したあと（`j = i / n`）の Hash の `i` 番目の組は `F[i]`（`hread`）で、組の数は呼んだときと同じ。
`J 0` は回し始めた（`each` の数を1つ増やした）状態で言う。満ちた区切り（`j < F.length / n`）は回している最中に渡す（`hY`）。
満ちていない最後の区切りは、`J (F.length / n)` が成り立つ状態の `each` の数を1つ戻した状態で渡す（`hYl`）。ブロックは成功して進むか、
`break` か例外で抜けてよい。利用者のブロックは呼び出しの後に作った番地を書き換えない（受け手の Hash は書き換えてよい）。
満ちていない最後の区切りのブロックが `break` か例外で抜けたときは、`Q` の代わりに `Ql` が成り立つ（そのときは数を戻さない）。
終わった状態は、割り切れるときは `J (F.length / n)` が成り立つ状態の数を1つ戻したもの、割り切れないときは最後の区切りのブロックが
`J (F.length / n + 1)` を成り立たせた状態。 -/
theorem hash_each_slice_mutL {W : Nat → Prop} {ms : Methods} {k n N a : Nat} {es F : List (Value × Value)} {d : Value}
    {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_slice&") (hN : 0 < N) (hN' : N < 2 ^ 62)
    (hnN : n = if 0 < es.length ∧ es.length < N then es.length else N) (hfuel : F.length < c.fuel)
    (hlen : es.length = F.length) (hal : a < h.length) (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q Ql : Error → St → Prop)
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
      (∃ d w s', Y [v] (hashIterSet (· - 1) a s) = (.error (.brkOut d w), s') ∧ ∀ E : Env, Ql (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] (hashIterSet (· - 1) a s) = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Ql (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 3) (blockName "Hash#each_slice") [.ref "Hash" a, .int N] { c with blk := some Y } st = (r, s') ∧
      ((∃ v' s1, r = .ok v' ∧ s'.env = st.env ∧
          (F.length % n = 0 → J (F.length / n) s1 ∧ s' = { hashIterSet (· - 1) a s1 with env := st.env }) ∧
          (0 < F.length % n → J (F.length / n + 1) s1 ∧ s' = { s1 with env := st.env })) ∨
       (∃ e s1, r = .error e ∧ Q e s1 ∧ s' = hashIterSet (· - 1) a s1) ∨
       (∃ e s1, r = .error e ∧ Ql e s1 ∧ s' = s1)) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : hashEachSliceBody.hasProcRet = false := by decide
  have hn : 0 < n := by split at hnN <;> omega
  have hlt : ¬ ((4611686018427387904 : Int) ≤ (N : Int)) := by omega
  have hn0 : N ≠ 0 := by omega
  have hha : st.heap[a]? = some (.hash es d m) := heap_of_hashGet hh
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_hashEachSliceB]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [hashEachSliceBody, Expr.assocEach, enumSizeArgE, numNotIntE, argErrE, enumrNewE, denote, blockGivenM, selfKey, blockMarker,
    List.lookup, rubym, arrLit, allocO,
    enumPushE, Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, cmpA, isAVH, isAV, Value.className, classAncestors, objectTail,
    reservedClassNames, evalBinOp_le, evalBinOp_ge, hlt, hn0,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  have hprL : hashSliceLimitE.assocEach.hasProcRet = false := by decide
  have hlim := hashSliceLimit_run (call := table ms (k + 2)) (c := { mode := c.mode, fuel := c.fuel, blk := some Y })
    (out := st.out) (H := st.heap) (F := st.frames)
    (E := [("%block", Value.bool true), ("self", Value.ref "Hash" a), ("%a", Value.int N)]) rfl rfl hh hnN
  simp only [hprL, hlim]
  simp [Env.set, List.filter, List.lookup]
  rw [sendBlock_hash]
  let W' : Nat → Prop := fun j => W j ∨ j = a
  let Wi : Nat → Prop := fun j => W' j ∨ h.length ≤ j
  let Wq : Nat → Prop := fun j => h.length ≤ j
  let E1 : Env := [("%r", Value.ref "Array" st.heap.length), ("%a", Value.int n), ("%s", Value.int es.length),
    ("%block", Value.bool true), ("self", Value.ref "Hash" a)]
  let ctx : Ctx := { mode := c.mode, fuel := c.fuel, blk := some Y }
  let I : Nat → St → Prop := fun i s => ∃ zs : List Value, zs.length = i ∧
    SliceInvV J zs n (.ref "Hash" a) Wq i { s with frames := s.env :: s.frames } ∧ HeapUpd Wi h s.heap ∧
    AssocTrack F h.length zs s.env s.heap
  let Q' : Error → St → Prop := fun e s => (∃ d w, e = .brkOut d w ∧ ∀ E : Env, Q e { s with env := E }) ∨
    ∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E }
  let S0 : St := St.mk E1 st.out (st.heap ++ [.arr []]) st.frames
  have hal' : a < st.heap.length := (List.getElem?_eq_some_iff.1 hha).1
  have hha0 : S0.heap[a]? = some (.hash es d m) := by
    simp only [S0]; rw [List.getElem?_append_left hal']; exact hha
  have hS0 : hashIterSet (· + 1) a S0 = { S0 with heap := S0.heap.set a (.hash es d (m + 1)) } := hashIterSet_heap hha0
  have h0 : I 0 (hashIterSet (· + 1) a S0) := by
    rw [hS0]
    have hset : (st.heap ++ [HeapObj.arr []]).set a (.hash es d (m + 1)) =
        st.heap.set a (.hash es d (m + 1)) ++ [.arr []] := List.set_append_left _ _ hal'
    refine ⟨[], rfl, ⟨E1, st.frames, st.env, st.heap.set a (.hash es d (m + 1)), [.arr []], st.heap.length, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, by simp only [S0, hset], by simp, hst.1, ?_, Nat.zero_le _, ?_⟩, ?_, assocTrack_nil⟩
    · simp only [S0, hset, slicePart_zero]; simp [arrGet]
    · rw [Nat.zero_div]
      simpa using hJ0
    · exact ((hst.mono fun j hj => .inl (.inl hj)).trans (HeapUpd.append _ _ _)).trans
        (HeapUpd.set (W := Wi) (.inl (.inr rfl)) _)
  have hstep : ∀ i (hi : i < F.length) s, I i s →
      (∃ v s', blockO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) ctx) [.ref "Array" s.heap.length]
          { s with heap := s.heap ++ [.arr [F[i].1, F[i].2]] } = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ e s', blockO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) ctx) [.ref "Array" s.heap.length]
          { s with heap := s.heap ++ [.arr [F[i].1, F[i].2]] } = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨zs, hzl, hsl, hu, htr⟩
    let v : Value := .ref "Array" s.heap.length
    let s1 : St := { s with heap := s.heap ++ [.arr [F[i].1, F[i].2]] }
    obtain ⟨q0, hr0, hq0, hq0'⟩ : ∃ q0, List.lookup "%r" s.env = some (.ref "Array" q0) ∧ q0 < s.heap.length ∧
        h.length ≤ q0 := by
      obtain ⟨E, F, _, _, _, q, hF, hr, -, -, -, -, -, -, -, -, hq2, hg, -⟩ := hsl
      simp only [List.cons.injEq] at hF
      obtain ⟨rfl, -⟩ := hF
      exact ⟨q, hr, arrGet_lt hg, hq2⟩
    let Wqs : Nat → Prop := fun j => h.length ≤ j ∧ (List.lookup "%r" s.env = some (.ref "Array" j) ∨ s1.heap.length ≤ j)
    have hsl1 : SliceInvV J (zs ++ [v]) n (.ref "Hash" a) Wqs i { s1 with frames := s1.env :: s1.frames } :=
      ((hsl.append _).snoc hzl v).retarget (fun E F q hF hr hq => by
        simp only [List.cons.injEq] at hF
        obtain ⟨rfl, -⟩ := hF
        exact ⟨hq, .inl hr⟩)
    have hu1 : HeapUpd Wi h s1.heap := hu.trans (HeapUpd.append _ _ _)
    have htr1 : AssocTrack F h.length (zs ++ [v]) s1.env s1.heap := htr.snoc hzl hi hu.1 hr0 hq0
    have hil : i < (zs ++ [v]).length := by simp [hzl]
    have hyi : (zs ++ [v])[i] = v := by simp [hzl]
    rcases slice_blk_stepBH (W := W') (Wu := W) (Wi := Wi) (Wq := Wqs) (ms := ms) (k := k) (c := c) (Y := Y) (Q := Q)
        (Fl := st.frames.length) hn (fun j hj => hj) (fun j hj => .inr hj.1) hJe hJh i hil s1 hsl1 hu1
        (fun j hj => ⟨Nat.le_trans hu1.1 hj, .inr hj⟩) (by
          intro j hj s2 v' hJ hu2 ⟨q, hv', hg⟩ ⟨q', hq', hwq, _⟩ hrel hfull
          rw [hv'] at hq'; cases hq'
          have hjl : j < F.length / n := by
            have h1 : (j + 1) * n ≤ F.length := by rw [Nat.succ_mul]; omega
            have h2 := (Nat.le_div_iff_mul_le hn).2 h1
            omega
          have htr2 := htr1.upd hrel (fun p _ hp hne hx => hx.elim hne (fun h => by omega)) (fun _ _ h => h)
          have hR : assocSliceR F n h.length j s2.heap v' := by
            rw [hv']
            refine assocSliceR_of htr2 hg hwq ?_
            simp only [List.length_append, List.length_singleton, hzl]
            omega
          exact hY j hjl s2 v' hJ hu2 hR) with ⟨v', s', e1, hu', hsl'⟩ | ⟨d, w, s', e1, -, hQ⟩ | ⟨cl, m, rv, s', e1, hQ⟩
    · left
      rw [hyi] at e1
      have hnX : ∀ p, h.length ≤ p → p < s1.heap.length → List.lookup "%r" s1.env ≠ some (.ref "Array" p) →
          ¬ (W p ∨ List.lookup "%r" s1.env = some (.ref "Array" p) ∨ s1.heap.length ≤ p) :=
        fun p hp hpl hne hx => hx.elim (hWt p hp) (fun hx => hx.elim hne (fun h => by omega))
      obtain ⟨q', hr', hq''⟩ : ∃ q', List.lookup "%r" s'.env = some (.ref "Array" q') ∧ Wqs q' := by
        obtain ⟨E, F, _, _, _, q, hF, hr, -, -, -, -, -, -, -, -, hq2, -⟩ := hsl'
        simp only [List.cons.injEq] at hF
        obtain ⟨rfl, -⟩ := hF
        exact ⟨q, hr, hq2⟩
      refine ⟨v', s', e1, zs ++ [v], by simp [hzl], hsl'.retarget (fun _ _ _ _ _ h => h.1),
        hu1.trans (hu'.mono fun j hj => ?_), htr1.upd hu' (fun p hp hpl hne => hnX p hp hpl hne) ?_⟩
      · rcases hj with hj | hj | hj
        · exact .inl (.inl hj)
        · rw [show s1.env = s.env from rfl, hr0] at hj; cases hj; exact .inr hq0'
        · exact .inr (Nat.le_trans hu1.1 hj)
      · intro p hp hrp
        rw [hr'] at hrp; cases hrp
        rcases hq''.2 with h' | h'
        · exact h'
        · omega
    · right
      rw [hyi] at e1
      exact ⟨_, s', e1, .inl ⟨d, w, rfl, hQ⟩⟩
    · right
      rw [hyi] at e1
      exact ⟨_, s', e1, .inr ⟨cl, m, rv, rfl, hQ⟩⟩
  have hh0 : hashGet S0.heap a = some (es, d, m) := hashGet_of_eq hha0
  have hreadI : ∀ i (hi : i < F.length) s, I i s →
      ∃ es' d' m', hashGet s.heap a = some (es', d', m') ∧ es'.length = F.length ∧ es'[i]? = some F[i] := by
    rintro i hi s ⟨_, _, ⟨E, F', E2, H1, t, q, -, -, -, -, -, -, -, -, hH, -, -, -, -, hJ⟩, -⟩
    obtain ⟨es', d', m', hg, hl', hz⟩ := hread i hi _ hJ
    exact ⟨es', d', m', by rw [show s.heap = H1 ++ t from hH]; exact hashGet_append_left hg, hl', hz⟩
  rcases each_assoc_mut (mode := c.mode) (bound := c.fuel) (st := S0)
      (blk := fun ws s => blockO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) ctx) ws s) I Q' hh0
      hlen hreadI hstep hfuel h0 with ⟨s', e, hI⟩ | ⟨e, s', e2, hq⟩
  · rw [show enumAssocEach = "%each_assoc" from rfl] at e
    obtain ⟨zs, hzl, ⟨E, F', E2, H1, t, q, hF, hr, hm, hx, hy, hc, ha, hself, hH, hq1, hq2, hg, hil, hJ⟩, hu', htr⟩ := hI
    simp only [List.cons.injEq] at hF
    obtain ⟨hE, hFr⟩ := hF
    obtain ⟨hb2, hb1, hb3⟩ := hashIterSet_upd (f := (· - 1)) (a := a) (s := s')
    erw [e, hb1]
    have hqa : ¬ q = a := by have : h.length ≤ q := hq2; omega
    have hgS : arrGet (hashIterSet (· - 1) a s').heap q = some (slicePart zs n zs.length) := by
      rw [hzl]; exact hb2.arrGet hqa hg
    have hlen' : (slicePart zs n zs.length).length = F.length % n := by
      rw [slicePart_length (Nat.le_refl _), hzl]
    have hr0 : List.lookup "%r" s'.env = some (.ref "Array" q) := by rw [hE]; exact hr
    have hm0 : List.lookup blockMarker s'.env = some (.bool true) := by rw [hE]; exact hm
    have hs0 : List.lookup "self" s'.env = some (.ref "Hash" a) := by rw [hE]; exact hself
    have hJs : J (F.length / n) s' := by
      have h1 := hJe _ _ s'.env (hJh _ _ t hJ)
      simp only at hH
      rw [← hH, ← hFr] at h1
      simpa using h1
    have hUs : HeapUpd W' h s'.heap := ⟨hu'.1, fun j hj hw => hu'.2 j hj (fun hx => hx.elim hw (fun hx => by omega))⟩
    have htrS : AssocTrack F h.length zs s'.env (hashIterSet (· - 1) a s').heap :=
      htr.upd hb2 (fun p hp _ _ hx => by omega) (fun _ _ h => h)
    dsimp only
    simp only [hr0]
    simp [dispatch_array, arraySendO, hgS, hlen', evalBinOp, liftE, intBinOp]
    by_cases hz : F.length % n = 0
    · have hzz : ¬ (0 : Int) < (F.length : Int) % (n : Int) := by rw [← Int.natCast_emod]; omega
      simp [hzz, hs0]
      refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, { s' with env := st.env }, fun _ => ⟨hJe _ _ _ hJs, ?_⟩,
        fun h => absurd hz (by omega)⟩⟩
      refine Eq.trans ?_ (congrArg (fun s : St => { s with env := st.env }) (hashIterSet_env _ _ s' st.env).symm)
      rw [hb1]
    · have hpos : 0 < F.length % n := Nat.pos_of_ne_zero hz
      have hR : assocSliceR F n h.length (F.length / n) (hashIterSet (· - 1) a s').heap (.ref "Array" q) := by
        refine assocSliceR_of htrS (by rw [hgS, ← hzl, slicePart_end hn]) hq2 (by rw [hzl])
      have hyl : yieldM [Value.ref "Array" q] { mode := c.mode, fuel := c.fuel, blk := some Y }
          { s' with heap := (hashIterSet (· - 1) a s').heap } =
          Y [Value.ref "Array" q] { s' with heap := (hashIterSet (· - 1) a s').heap } :=
        yieldM_run rfl (st := { s' with heap := (hashIterSet (· - 1) a s').heap }) hm0 _
      have hzz : (0 : Int) < (F.length : Int) % (n : Int) := by rw [← Int.natCast_emod]; omega
      simp [hzz, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, Env.lookup_of_lookup hr0]
      erw [hyl]
      rcases hYl hpos s' _ hJs hUs hR with ⟨v', s3, hY2, he3, hJ3⟩ | ⟨d0, w, s3, hY2, hQ⟩ | ⟨cl, m0, rv, s3, hY2, hQ⟩
      · rw [hb1] at hY2
        erw [hY2]
        simp [he3, hs0]
        exact ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, s3, fun h => absurd h hz, fun _ => ⟨hJ3, rfl⟩⟩⟩
      · rw [hb1] at hY2
        erw [hY2]
        exact ⟨_, _, rfl, .inr (.inr ⟨_, rfl, by simpa using hQ s3.env⟩)⟩
      · rw [hb1] at hY2
        erw [hY2]
        exact ⟨_, _, rfl, .inr (.inr ⟨_, rfl, by simpa using hQ s3.env⟩)⟩
  · rw [show enumAssocEach = "%each_assoc" from rfl] at e2
    erw [e2]
    rcases hq with ⟨d0, w, rfl, hQ⟩ | ⟨cl, m0, rv, rfl, hQ⟩
    · exact ⟨_, _, rfl, .inr (.inl ⟨_, rfl, s', by simpa using hQ s'.env, rfl⟩)⟩
    · exact ⟨_, _, rfl, .inr (.inl ⟨_, rfl, s', by simpa using hQ s'.env, rfl⟩)⟩

/-- **Hash の `each_slice(n) { ... }`（回しているあいだだけ Hash の番地を書き換える形）**: 番地 `a` の Hash（組の列 `es`）の
`each_slice(n)`（`0 < n < 2^62`）は、組の配列を `n` 個ずつに区切った、呼び出しの前のヒープ `h` より後ろの新しい配列を順に渡す
（`assocSliceR es n h.length`）。区切りの中の組の配列も `h` より後ろ。回しているあいだだけ Hash の番地 `a` を書き換え（動いている
`each` の数）、最後の区切り（`n` 個に満たないもの）を渡す前に戻す。ブロックは成功して進むか、`break` か例外で抜けてよい。利用者の
ブロックは Hash と、呼び出しの後に作った番地を書き換えない。 例外で抜けたあとも Hash の番地が戻る（`ChunkStopsETX`。docs/decisions/2026-12-09-pred-exc-restore.md）。
区切りを渡すときの Hash は組と既定値が変わらず（`HashIterAt`）、満ちた区切り（`j < es.length / n`）は回している最中（数が 0 でない）に
渡す。満ちていない最後の区切りは数を戻してから渡す（CRuby の `enum_each_slice` も `each` が終わってから渡す。
docs/decisions/2026-12-10-hash-slice-cons-inner-add.md）。`hash_each_slice_mutL` の、Hash を書き換えない場合
（docs/decisions/2026-12-10-hash-slice-full-add.md）。 -/
theorem hash_each_slice_stopsETXI_lim {B X : Prop} {W : Nat → Prop} {ms : Methods} {k n N a : Nat}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_slice&") (hN : 0 < N) (hN' : N < 2 ^ 62)
    (hnN : n = if 0 < es.length ∧ es.length < N then es.length else N) (hfuel : es.length < c.fuel)
    (haW : ¬ W a) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hh : hashGet h a = some (es, d, m)) :
    ChunkStopsETX B X W (· = a) (fun y s => table ms (k + 3) (blockName "Hash#each_slice") [.ref "Hash" a, .int N]
      { c with blk := some y } s) (fun _ => True) h (sliceLen es.length n)
      (fun j H v => assocSliceR es n h.length j H v ∧ HashIterAt H a es d (j < es.length / n)) := by
  intro Y st J Q _ hst hJe hJT hQT hJ0 hY
  have hn : 0 < n := by split at hnN <;> omega
  have hal : a < h.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hha : hashGet st.heap a = some (es, d, m) := hashGet_upd hst haW hh
  have hsl : a < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hha)).1
  let Wa : Nat → Prop := fun j => W j ∨ j = a
  let J' : Nat → St → Prop := fun i s => J i s ∧
    (i ≤ es.length / n → HeapUpd Wa h s.heap ∧ hashGet s.heap a = some (es, d, m + 1)) ∧
    (es.length / n < i → HeapUpd W h s.heap)
  let Q' : Error → St → Prop := fun e s => Q e s ∧
    (B → ∀ d0 w, e = .brkOut d0 w → HeapUpd Wa h s.heap ∧ hashGet s.heap a = some (es, d, m + 1)) ∧
    (X → ∀ cl m0 rv, e = .exc cl m0 rv → HeapUpd Wa h s.heap ∧ hashGet s.heap a = some (es, d, m + 1))
  let Ql : Error → St → Prop := fun e s => Q e s ∧
    (B → ∀ d0 w, e = .brkOut d0 w → HeapUpd W h s.heap) ∧ (X → ∀ cl m0 rv, e = .exc cl m0 rv → HeapUpd W h s.heap)
  obtain ⟨r, s', hrun, hcase⟩ := hash_each_slice_mutL (F := es) (k := k) (c := c) hms hN hN' hnN hfuel rfl hal hWt
    Y st J' Q' Ql hst hha
    (fun i s e hJ => ⟨hJe i s e hJ.1, hJ.2.1, hJ.2.2⟩)
    (fun i s t hJ => ⟨hJT i s _ hJ.1 (HeapUpd.append _ _ _),
      fun hi => ⟨(hJ.2.1 hi).1.trans (HeapUpd.append _ _ _), hashGet_append_left (hJ.2.1 hi).2⟩,
      fun hi => (hJ.2.2 hi).trans (HeapUpd.append _ _ _)⟩)
    ⟨by simpa using hJT 0 st _ hJ0 (HeapUpd.set (W := fun x => x = a) rfl _),
      fun _ => ⟨(hst.mono fun _ h => .inl h).trans (HeapUpd.set (W := Wa) (.inr rfl) _), by simp [hashGet, hsl]⟩,
      fun h => absurd h (Nat.not_lt_zero _)⟩
    (fun i hi s hJ => ⟨es, d, m + 1, (hJ.2.1 (Nat.div_le_div_right (Nat.le_of_lt hi))).2, rfl, List.getElem?_eq_getElem hi⟩)
    (by
      intro j hj s v ⟨hJ, hJa, _⟩ hu2 hR
      obtain ⟨hu, hg⟩ := hJa (Nat.le_of_lt hj)
      have hjl : j < sliceLen es.length n := by
        have h1 := (Nat.le_div_iff_mul_le hn).1 (show j + 1 ≤ es.length / n by omega)
        rw [Nat.succ_mul] at h1
        exact (lt_sliceLen_iff hn).2 (by omega)
      rcases hY j hjl s v hJ hu2 ⟨hR, m + 1, hg, fun _ => Nat.succ_ne_zero m⟩ with
        ⟨v', s', a1, a2, a3, a4⟩ | ⟨d0, w0, s', a1, a2, hB, a3⟩ | ⟨cl, m0, rv, s', a1, hX, a3⟩
      · exact .inl ⟨v', s', a1, a2, a3, a4, fun _ => ⟨hu.trans (a3.mono fun _ h => .inl h), hashGet_upd a3 haW hg⟩,
          fun h => absurd h (by omega)⟩
      · exact .inr (.inl ⟨d0, w0, s', a1, a2, fun E => ⟨a3 E, fun hb _ _ _ =>
          ⟨hu.trans ((hB hb).mono fun _ h => .inl h), hashGet_upd (hB hb) haW hg⟩, fun _ _ _ _ h => by cases h⟩⟩)
      · exact .inr (.inr ⟨cl, m0, rv, s', a1, fun E => ⟨a3 E, (fun _ _ _ h => by cases h), fun hx _ _ _ _ =>
          ⟨hu.trans ((hX hx).mono fun _ h => .inl h), hashGet_upd (hX hx) haW hg⟩⟩⟩))
    (by
      intro hpos s v ⟨hJ, hJa, _⟩ _ hR
      obtain ⟨hu, hg⟩ := hJa (Nat.le_refl _)
      obtain ⟨hb2, hb1, -⟩ := hashIterSet_upd (f := (· - 1)) (a := a) (s := s)
      have hsl' : a < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg)).1
      have hHs : (hashIterSet (· - 1) a s).heap = s.heap.set a (.hash es d m) := by
        rw [hashIterSet_heap (heap_of_hashGet hg)]; rfl
      have hUs : HeapUpd W h (hashIterSet (· - 1) a s).heap := by
        rw [hHs]; exact heapUpd_set_back (hu.mono fun _ h => .inl h) (heap_of_hashGet hh)
      have hJs : J (es.length / n) (hashIterSet (· - 1) a s) := by rw [hb1]; exact hJT _ _ _ hJ hb2
      have hlt : es.length / n < sliceLen es.length n := by rw [sliceLen_of_ndvd hn (by omega)]; omega
      have hgs : hashGet (hashIterSet (· - 1) a s).heap a = some (es, d, m) := by
        rw [hHs]; exact hashGet_of_eq (List.getElem?_set_self hsl')
      rcases hY _ hlt _ v hJs (hUs.mono fun _ h => .inl h) ⟨hR, m, hgs, fun h => absurd h (Nat.lt_irrefl _)⟩ with
        ⟨v', s3, a1, a2, a3, a4⟩ | ⟨d0, w0, s3, a1, -, hB, a3⟩ | ⟨cl, m0, rv, s3, a1, hX, a3⟩
      · refine .inl ⟨v', s3, a1, by rw [a2, hb1], a4, fun h => absurd h (by omega), fun _ => hUs.trans a3⟩
      · exact .inr (.inl ⟨d0, w0, s3, a1, fun E => ⟨a3 E, fun hb _ _ _ => hUs.trans (hB hb), fun _ _ _ _ h => by cases h⟩⟩)
      · exact .inr (.inr ⟨cl, m0, rv, s3, a1, fun E => ⟨a3 E, (fun _ _ _ h => by cases h), fun hx _ _ _ _ =>
          hUs.trans (hX hx)⟩⟩))
  refine ⟨r, s', hrun, ?_⟩
  rcases hcase with ⟨v', s1, hr, henv, hdiv, hndiv⟩ | ⟨e, s1, hr, ⟨hQ, hB, hX⟩, rfl⟩ | ⟨e, s1, hr, ⟨hQ, hB, hX⟩, rfl⟩
  · by_cases hz : es.length % n = 0
    · obtain ⟨⟨hJ, hJa, _⟩, rfl⟩ := hdiv hz
      obtain ⟨hu, hg⟩ := hJa (Nat.le_refl _)
      obtain ⟨hb2, hb1, -⟩ := hashIterSet_upd (f := (· - 1)) (a := a) (s := s1)
      rw [sliceLen_of_dvd hn hz]
      refine .inl ⟨v', hr, henv, ?_, ?_⟩
      · show HeapUpd W h (hashIterSet (· - 1) a s1).heap
        rw [hashIterSet_heap (heap_of_hashGet hg)]
        exact heapUpd_set_back (hu.mono fun _ h => .inl h) (heap_of_hashGet hh)
      · rw [hb1]; exact hJe _ _ _ (hJT _ _ _ hJ hb2)
    · obtain ⟨⟨hJ, _, hJb⟩, rfl⟩ := hndiv (Nat.pos_of_ne_zero hz)
      rw [sliceLen_of_ndvd hn hz]
      exact .inl ⟨v', hr, henv, hJb (Nat.lt_succ_self _), hJe _ _ _ hJ⟩
  · obtain ⟨hb2, hb1, hb3⟩ := hashIterSet_upd (f := (· - 1)) (a := a) (s := s1)
    refine .inr ⟨e, hr, by rw [hb1]; exact hQT _ _ _ hQ hb2 hb3, fun hb d0 w he => ?_, fun hx cl m0 rv he => ?_⟩
    · obtain ⟨hu, hg⟩ := hB hb d0 w he
      rw [hashIterSet_heap (heap_of_hashGet hg)]
      exact heapUpd_set_back (hu.mono fun _ h => .inl h) (heap_of_hashGet hh)
    · obtain ⟨hu, hg⟩ := hX hx cl m0 rv he
      rw [hashIterSet_heap (heap_of_hashGet hg)]
      exact heapUpd_set_back (hu.mono fun _ h => .inl h) (heap_of_hashGet hh)
  · exact .inr ⟨e, hr, hQ, hB, hX⟩

/-- `chunkStopsETX_mono_R` の、回数より小さい添字でだけ関係を移せばよい形。 -/
theorem chunkStopsETX_mono_R_lt {B X : Prop} {W T : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap}
    {n : Nat} {R R' : Nat → Heap → Value → Prop} (hR : ∀ i, i < n → ∀ H v, R' i H v → R i H v)
    (hc : ChunkStopsETX B X W T run P h n R') : ChunkStopsETX B X W T run P h n R :=
  fun y st J Q hP hst hJe hJT hQT hJ0 hy =>
    hc y st J Q hP hst hJe hJT hQT hJ0 (fun i hi s v hJ hu hr => hy i hi s v hJ hu (hR i hi _ _ hr))

/-- 区切りが1つだけのとき（`0 < L ≤ n`）。 -/
theorem sliceLen_one {L n : Nat} (hL : 0 < L) (hLn : L ≤ n) : sliceLen L n = 1 := by
  unfold sliceLen
  exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)

/-- **Hash の `each_slice(n) { ... }`（回している最中かを渡す形）**: `hash_each_slice_stopsETXI_lim` の、区切りの大きさを受け手の数で
抑えたあとの形を、引数の `n` で言い直したもの。区切りを渡すときの Hash は組と既定値が変わらず（`HashIterAt`）、満ちた区切り
（`j < es.length / n`）と、組の数が `n` より少ないときの唯一の区切りは、回している最中（数が 0 でない）に渡す。`n` 個以上の組があって
満ちていない最後の区切りだけは、数を戻してから渡す（CRuby の `enum_each_slice` が `limit_by_enum_size` で区切りの大きさを
`size` で抑え、残りは `each` の後で渡すのと同じ。docs/decisions/2026-12-10-hash-slice-cons-inner-add.md）。 -/
theorem hash_each_slice_stopsETXI {B X : Prop} {W : Nat → Prop} {ms : Methods} {k n a : Nat} {es : List (Value × Value)} {d : Value}
    {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_slice&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (haW : ¬ W a) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hh : hashGet h a = some (es, d, m)) :
    ChunkStopsETX B X W (· = a) (fun y s => table ms (k + 3) (blockName "Hash#each_slice") [.ref "Hash" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (sliceLen es.length n)
      (fun j H v => assocSliceR es n h.length j H v ∧ HashIterAt H a es d (j < es.length / n ∨ es.length < n)) := by
  by_cases hc : 0 < es.length ∧ es.length < n
  · have hl := hash_each_slice_stopsETXI_lim (B := B) (X := X) (k := k) (c := c) (n := es.length) (N := n) hms hn hn'
      (by simp [hc]) hfuel haW hWt hh
    rw [sliceLen_one hc.1 (Nat.le_refl _), ← sliceLen_one hc.1 (Nat.le_of_lt hc.2)] at hl
    refine chunkStopsETX_mono_R_lt (fun i hi H v ⟨hr, mh, hg, hb⟩ => ?_) hl
    rw [sliceLen_one hc.1 (Nat.le_of_lt hc.2)] at hi
    obtain rfl : i = 0 := by omega
    obtain ⟨q, ps, hv, hq, hgq, hpl, hp⟩ := hr
    refine ⟨⟨q, ps, hv, hq, hgq, by rw [hpl]; simp; omega, fun t ht => by simpa using hp t ht⟩, mh, hg, fun _ => hb ?_⟩
    rw [Nat.div_self hc.1]; omega
  · have hl := hash_each_slice_stopsETXI_lim (B := B) (X := X) (k := k) (c := c) (n := n) (N := n) hms hn hn'
      (by simp [hc]) hfuel haW hWt hh
    refine chunkStopsETX_mono_R_lt (fun i hi H v ⟨hr, mh, hg, hb⟩ => ⟨hr, mh, hg, fun hx => hb ?_⟩) hl
    rcases hx with hx | hx
    · exact hx
    · have hL0 : es.length = 0 := by omega
      have h0 : sliceLen 0 n = 0 := by unfold sliceLen; exact Nat.div_eq_of_lt (by omega)
      rw [hL0, h0] at hi; omega

/-- `hash_each_slice_stopsETXI` から、渡すときに Hash が回っている最中かどうかを忘れた形（`chunkStopsETX_mono_R`）。 -/
theorem hash_each_slice_stopsETXH {B X : Prop} {W : Nat → Prop} {ms : Methods} {k n a : Nat} {es : List (Value × Value)} {d : Value}
    {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_slice&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (haW : ¬ W a) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hh : hashGet h a = some (es, d, m)) :
    ChunkStopsETX B X W (· = a) (fun y s => table ms (k + 3) (blockName "Hash#each_slice") [.ref "Hash" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (sliceLen es.length n)
      (fun j H v => assocSliceR es n h.length j H v ∧ HashHas H a es d) :=
  chunkStopsETX_mono_R (fun _ _ _ hr => ⟨hr.1, hr.2.has⟩) (hash_each_slice_stopsETXI hms hn hn' hfuel haW hWt hh)

/-- `hash_each_slice_stopsETXH` から、渡すときの Hash の中身（`HashHas`）を忘れた形（`chunkStopsETX_mono_R`）。 -/
theorem hash_each_slice_stopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k n a : Nat} {es : List (Value × Value)} {d : Value}
    {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_slice&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (haW : ¬ W a) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hh : hashGet h a = some (es, d, m)) :
    ChunkStopsETX B X W (· = a) (fun y s => table ms (k + 3) (blockName "Hash#each_slice") [.ref "Hash" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (sliceLen es.length n) (assocSliceR es n h.length) :=
  chunkStopsETX_mono_R (fun _ _ _ hr => hr.1) (hash_each_slice_stopsETXH hms hn hn' hfuel haW hWt hh)

/-- `hash_each_slice_stopsETXH` の `break`・例外のあとの性質を使わない形（`B`・`X` が偽）。ブロックは渡された区切りのほかに、
受け手の Hash の組 `es` と既定値 `d` を読める（`HashHas`）。 -/
theorem hash_each_slice_stopsETH {W : Nat → Prop} {ms : Methods} {k n a : Nat} {es : List (Value × Value)} {d : Value}
    {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_slice&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (haW : ¬ W a) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hh : hashGet h a = some (es, d, m)) :
    ChunkStopsET W (· = a) (fun y s => table ms (k + 3) (blockName "Hash#each_slice") [.ref "Hash" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (sliceLen es.length n)
      (fun j H v => assocSliceR es n h.length j H v ∧ HashHas H a es d) :=
  chunkStopsET_of_B (chunkStopsETB_of_X (hash_each_slice_stopsETXH hms hn hn' hfuel haW hWt hh))

/-- `hash_each_slice_stopsETX` の `X` が偽の場合（`chunkStopsETB_of_X`）。 -/
theorem hash_each_slice_stopsETB {B : Prop} {W : Nat → Prop} {ms : Methods} {k n a : Nat} {es : List (Value × Value)} {d : Value}
    {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_slice&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (haW : ¬ W a) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hh : hashGet h a = some (es, d, m)) :
    ChunkStopsETB B W (· = a) (fun y s => table ms (k + 3) (blockName "Hash#each_slice") [.ref "Hash" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (sliceLen es.length n) (assocSliceR es n h.length) :=
  chunkStopsETB_of_X (hash_each_slice_stopsETX hms hn hn' hfuel haW hWt hh)

/-- `hash_each_slice_stopsETB` の `B` が偽の場合（`chunkStopsET_of_B`）。 -/
theorem hash_each_slice_stopsET {W : Nat → Prop} {ms : Methods} {k n a : Nat} {es : List (Value × Value)} {d : Value}
    {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_slice&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (haW : ¬ W a) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hh : hashGet h a = some (es, d, m)) :
    ChunkStopsET W (· = a) (fun y s => table ms (k + 3) (blockName "Hash#each_slice") [.ref "Hash" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (sliceLen es.length n) (assocSliceR es n h.length) :=
  chunkStopsET_of_B (hash_each_slice_stopsETB hms hn hn' hfuel haW hWt hh)

theorem sendBlock_hash_enum (call : Callee) (a : Nat) {f : String} (hf : enumFallback "Hash" f true = true)
    (vs : List Value) (blk : Block) (c : Ctx) (st : St) :
    sendBlock call (.ref "Hash" a) f vs blk c st =
      callBlockO (call (blockName (methodKey "Hash" f)) (.ref "Hash" a :: vs)
        { c with blk := some (yieldBlkO blk.ps blk.ls (blk.body c)) }) st := by
  simp [sendBlock, blockDispatchO, pairBlockName_of_fallback hf, hf]

theorem builtinEnumTarget_hashEachSlice : ∃ E, builtinEnumTarget? "Hash#each_slice" =
    some (enumMethod "Hash" "each_slice" [cmpA] [] (enumSizeArgE "each_slice" "invalid slice size"
      (.ite .blockGiven E (enumrNewE "each_slice" (.var cmpA)))), false) ∧ E.hasProcRet = false :=
  ⟨_, by with_unfolding_all rfl, by with_unfolding_all decide⟩

/-- **ブロックなしの `h.each_slice(n)`**（`0 < n < 2^62`）は、ヒープの末尾に、受け手の Hash と `each_slice` と `n` を覚えた
Enumerator を作る（`range_each_slice_enumr` の Hash 版）。 -/
theorem hash_each_slice_enumr {ms : Methods} {k a : Nat} {c : Ctx} {st : St} {n : Int}
    (hms : EnumrFree ms) (hr : NoDef ms "Hash#each_slice") (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Hash" a) "each_slice" [.int n] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .ref "Hash" a ∧
      Env.lookup fs enumrMeth = .sym "each_slice" ∧ Env.lookup fs enumrArg = .int n := by
  obtain ⟨E, ht, hE⟩ := builtinEnumTarget_hashEachSlice
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hpr : (enumSizeArgE "each_slice" "invalid slice size" (.ite .blockGiven E (enumrNewE "each_slice" (.var cmpA)))).hasProcRet
      = false := by
    simp [enumSizeArgE, numNotIntE, outOfModelE, Expr.hasProcRet, Expr.hasProcRetList, hE, enumrNewE, argErrE]
  have hlt : ¬ (4611686018427387904 : Int) ≤ n := by omega
  have hle : ¬ n ≤ 0 := by omega
  have hfb : enumFallback "Hash" "each_slice" false = true := by decide
  simp [dispatch, dispatchO, hfb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, ht, invokeBuiltinO, invokeDefO, enumMethod]
  simp only [hpr, withHomeO_false]
  simp [hlt, hle, enumSizeArgE, numNotIntE, argErrE, enumrNewE, denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey,
    denoteArgs_cons, denoteArgs_nil, newObj, ctorName, methodKey, symLit, cmpA, var, isAVH, isAV, Value.className,
    classAncestors, objectTail, reservedClassNames, evalBinOp_le, Env.lookup]
  simp only [table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup, catchRetO]

/-- 番地 `b` の Enumerator が、Hash の `each_slice(n)` を覚えていれば、その `%each_pack` は、受けた値をそのまま `yield` する
ブロックをつけて Hash の `each_slice(n)` を呼ぶ。 -/
theorem hash_slice_pack_unfold {ms : Methods} {k b a : Nat} {n : Int} {fs : List (String × Value)}
    {c : Ctx} {Y : Blk} {st : St} (hms0 : NoDef ms "Enumerator#%each_pack&") (hf : fieldsGet st.heap b = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a) (hmeth : Env.lookup fs enumrMeth = .sym "each_slice")
    (harg : Env.lookup fs enumrArg = .int n) :
    table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some Y } st =
      blockCallEnd st.env (callBlockO (table ms (k + 3) (blockName "Hash#each_slice") [.ref "Hash" a, .int n]
        { c with blk := some (fwdBlk (table ms (k + 3)) c [enumX, enumY] Y) })
        { st with env := [("%block", .bool true), ("self", .ref "Enumerator" b)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms0
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs : caseSelect c.mode (Value.sym "each_slice") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 10 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 10 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[10]'_ = enumrCallE true ("each_slice", true, false) from rfl,
    denote_enumrCallE_each_slice _ rfl hf hrecv (by decide)]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg,
    denoteArgs_cons, denoteArgs_nil, List.lookup]
  rw [sendBlock_hash_enum _ _ (by decide)]
  rfl

/-! ## Hash の `each_cons` -/

/-- Hash の `each_cons` の本体（Enumerable の `each_cons` の `self.each` を `self.%each_assoc` にしたもの）。 -/
def hashEachConsBody : Expr := arrEachConsBody.assocEach

theorem builtinEnumTarget_hashEachConsB :
    builtinEnumTarget? "Hash#each_cons&" =
      some (enumMethod "Hash" "each_cons" [cmpA] [] hashEachConsBody, true) := by
  kernel_rfl

/-- **ブロックが受け手の値を書き換えてよい Hash の `each_cons(n) { ... }`**: 番地 `a` の Hash（呼んだときの組の列 `es`）の
`each_cons(n)`（`0 < n < 2^62`）は、読む組の列 `F` の長さ `n` の窓を、呼び出しの前のヒープ `h` より後ろの新しい配列にして順に渡す
（`assocConsR F n h.length`）。`F` は利用者のブロックの不変条件 `J` で決まる: `j` 個の窓を渡したあと（`i` 個目までを読み、`j = i + 1 - n`）の
Hash の `i` 番目の組は `F[i]`（`hread`）で、組の数は呼んだときと同じ。`J 0` は回し始めた（`each` の数を1つ増やした）状態で言う。
ブロックは成功して進むか、`break` か例外で抜けてよい。利用者のブロックは呼び出しの後に作った番地を書き換えない（受け手の Hash は書き換えて
よい。docs/decisions/2026-12-10-hash-cons-rewrite.md）。終わった状態は、`J`・`Q` が成り立つ状態の `each` の数を1つ戻したもの。 -/
theorem hash_each_cons_mut {W : Nat → Prop} {ms : Methods} {k n a : Nat} {es F : List (Value × Value)} {d : Value}
    {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : F.length < c.fuel)
    (hlen : es.length = F.length) (hal : a < h.length) (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hst : HeapUpd W h st.heap) (hh : hashGet st.heap a = some (es, d, m))
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 { st with heap := st.heap.set a (.hash es d (m + 1)) })
    (hread : ∀ i (hi : i < F.length) s, J (i + 1 - n) s →
      ∃ es' d' m', hashGet s.heap a = some (es', d', m') ∧ es'.length = F.length ∧ es'[i]? = some F[i])
    (hY : ∀ i (_ : i < F.length + 1 - n) s v, J i s → HeapUpd (fun j => W j ∨ j = a) h s.heap →
      assocConsR F n h.length i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 3) (blockName "Hash#each_cons") [.ref "Hash" a, .int n] { c with blk := some Y } st = (r, s') ∧
      ((∃ v' s1, r = .ok v' ∧ s1.env = st.env ∧ J (F.length + 1 - n) s1 ∧ s' = hashIterSet (· - 1) a s1) ∨
       (∃ e s1, r = .error e ∧ Q e s1 ∧ s' = hashIterSet (· - 1) a s1)) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr2 : consBlkE.hasProcRet = false := by decide
  have hlt : ¬ ((4611686018427387904 : Int) ≤ (n : Int)) := by omega
  have hn0 : n ≠ 0 := by omega
  have hha : st.heap[a]? = some (.hash es d m) := heap_of_hashGet hh
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_hashEachConsB]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [hashEachConsBody, arrEachConsBody, Expr.assocEach, enumSizeArgE, numNotIntE, argErrE, enumrNewE, denote, blockGivenM, selfKey, blockMarker,
    List.lookup, rubym, arrLit, allocO,
    Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, hpr2, cmpA, isAVH, isAV, Value.className, classAncestors, objectTail,
    reservedClassNames, evalBinOp_le, evalBinOp_ge, hlt, hn0,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  rw [sendBlock_hash]
  let W' : Nat → Prop := fun j => W j ∨ j = a
  let Wi : Nat → Prop := fun j => W' j ∨ h.length ≤ j
  let Wq : Nat → Prop := fun j => h.length ≤ j
  let E1 : Env := [("%r", Value.ref "Array" st.heap.length), ("%block", Value.bool true), ("self", Value.ref "Hash" a),
    ("%a", Value.int n)]
  let ctx : Ctx := { mode := c.mode, fuel := c.fuel, blk := some Y }
  let I : Nat → St → Prop := fun i s => ∃ zs : List Value, zs.length = i ∧
    ConsInvV J zs n (.ref "Hash" a) h Wq i { s with frames := s.env :: s.frames } ∧ HeapUpd Wi h s.heap ∧
    AssocTrack F h.length zs s.env s.heap
  let Q' : Error → St → Prop := fun e s => (∃ d w, e = .brkOut d w ∧ ∀ E : Env, Q e { s with env := E }) ∨
    ∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E }
  let S0 : St := St.mk E1 st.out (st.heap ++ [.arr []]) st.frames
  have hal' : a < st.heap.length := (List.getElem?_eq_some_iff.1 hha).1
  have hha0 : S0.heap[a]? = some (.hash es d m) := by
    simp only [S0]; rw [List.getElem?_append_left hal']; exact hha
  have hS0 : hashIterSet (· + 1) a S0 = { S0 with heap := S0.heap.set a (.hash es d (m + 1)) } := hashIterSet_heap hha0
  have h0 : I 0 (hashIterSet (· + 1) a S0) := by
    rw [hS0]
    have hset : (st.heap ++ [HeapObj.arr []]).set a (.hash es d (m + 1)) =
        st.heap.set a (.hash es d (m + 1)) ++ [.arr []] := List.set_append_left _ _ hal'
    refine ⟨[], rfl, ⟨E1, st.frames, st.env, st.heap.set a (.hash es d (m + 1)), [.arr []], st.heap.length, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, by simp only [S0, hset], fun _ => by simp, hst.1, hst.1, ?_, Nat.zero_le _, ?_⟩, ?_, assocTrack_nil⟩
    · simp only [S0, hset, consPart_zero]; simp [arrGet]
    · rw [show 0 + 1 - n = 0 by omega]
      simpa using hJ0
    · exact ((hst.mono fun j hj => .inl (.inl hj)).trans (HeapUpd.append _ _ _)).trans
        (HeapUpd.set (W := Wi) (.inl (.inr rfl)) _)
  have hstep : ∀ i (hi : i < F.length) s, I i s →
      (∃ v s', (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE)).run [.ref "Array" s.heap.length]
          ctx { s with heap := s.heap ++ [.arr [F[i].1, F[i].2]] } = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ e s', (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE)).run [.ref "Array" s.heap.length]
          ctx { s with heap := s.heap ++ [.arr [F[i].1, F[i].2]] } = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨zs, hzl, hsl, hu, htr⟩
    let v : Value := .ref "Array" s.heap.length
    let s1 : St := { s with heap := s.heap ++ [.arr [F[i].1, F[i].2]] }
    obtain ⟨q0, hr0, hq0, hq0'⟩ : ∃ q0, List.lookup "%r" s.env = some (.ref "Array" q0) ∧ q0 < s.heap.length ∧
        h.length ≤ q0 := by
      obtain ⟨E, F, _, _, _, q, hF, hr, -, -, -, -, -, -, -, -, hq2, -, hg, -⟩ := hsl
      simp only [List.cons.injEq] at hF
      obtain ⟨rfl, -⟩ := hF
      exact ⟨q, hr, arrGet_lt hg, hq2⟩
    let Wqs : Nat → Prop := fun j => h.length ≤ j ∧ (List.lookup "%r" s.env = some (.ref "Array" j) ∨ s1.heap.length ≤ j)
    have hsl1 : ConsInvV J (zs ++ [v]) n (.ref "Hash" a) h Wqs i { s1 with frames := s1.env :: s1.frames } :=
      ((hsl.append _).snoc hzl v).retarget (fun E F q hF hr hq => by
        simp only [List.cons.injEq] at hF
        obtain ⟨rfl, -⟩ := hF
        exact ⟨hq, .inl hr⟩)
    have hu1 : HeapUpd Wi h s1.heap := hu.trans (HeapUpd.append _ _ _)
    have htr1 : AssocTrack F h.length (zs ++ [v]) s1.env s1.heap := htr.snoc hzl hi hu.1 hr0 hq0
    have hil : i < (zs ++ [v]).length := by simp [hzl]
    have hyi : (zs ++ [v])[i] = v := by simp [hzl]
    rcases cons_blk_stepBH (W := W') (Wu := W) (Wi := Wi) (Wq := Wqs) (ms := ms) (k := k) (c := c) (Y := Y) (Q := Q)
        (Fl := st.frames.length) hn hn' (by simp [hzl]; omega) (fun j hj hw => hw.elim (hWt j hj) (fun h => by omega))
        (fun _ h => .inl h) (fun j hj => hj) (fun j hj => .inr hj.1) hJe hJh i hil s1 hsl1 hu1
        (fun j hj => ⟨Nat.le_trans hu1.1 hj, .inr hj⟩) (by
          intro j hj s2 v' hJ hu2 ⟨q, hv', hg⟩ ⟨q', hq', hwq⟩ hrel
          rw [hv'] at hq'; cases hq'
          have hjl : j < F.length + 1 - n := by simp [hzl] at hj; omega
          have htr2 := htr1.upd hrel (fun p _ hp hne hx => hx.elim hne (fun h => by omega)) (fun _ _ h => h)
          have hR : assocConsR F n h.length j s2.heap v' := by
            rw [hv']
            refine assocConsR_of htr2 hg hwq ?_
            simp only [List.length_append, List.length_singleton, hzl] at hj ⊢
            omega
          exact hY j hjl s2 v' hJ hu2 hR) with ⟨v', s', e1, hu', hsl'⟩ | ⟨d, w, s', e1, -, hQ⟩ | ⟨cl, m, rv, s', e1, hQ⟩
    · left
      rw [hyi] at e1
      have hnX : ∀ p, h.length ≤ p → p < s1.heap.length → List.lookup "%r" s1.env ≠ some (.ref "Array" p) →
          ¬ (W p ∨ List.lookup "%r" s1.env = some (.ref "Array" p) ∨ s1.heap.length ≤ p) :=
        fun p hp hpl hne hx => hx.elim (hWt p hp) (fun hx => hx.elim hne (fun h => by omega))
      obtain ⟨q', hr', hq''⟩ : ∃ q', List.lookup "%r" s'.env = some (.ref "Array" q') ∧ Wqs q' := by
        obtain ⟨E, F, _, _, _, q, hF, hr, -, -, -, -, -, -, -, -, -, hq2, -⟩ := hsl'
        simp only [List.cons.injEq] at hF
        obtain ⟨rfl, -⟩ := hF
        exact ⟨q, hr, hq2⟩
      refine ⟨v', s', e1, zs ++ [v], by simp [hzl], hsl'.retarget (fun _ _ _ _ _ h => h.1),
        hu1.trans (hu'.mono fun j hj => ?_), htr1.upd hu' (fun p hp hpl hne => hnX p hp hpl hne) ?_⟩
      · rcases hj with hj | hj | hj
        · exact .inl (.inl hj)
        · rw [show s1.env = s.env from rfl, hr0] at hj; cases hj; exact .inr hq0'
        · exact .inr (Nat.le_trans hu1.1 hj)
      · intro p hp hrp
        rw [hr'] at hrp; cases hrp
        rcases hq''.2 with h' | h'
        · exact h'
        · omega
    · right
      rw [hyi] at e1
      exact ⟨_, s', e1, .inl ⟨d, w, rfl, hQ⟩⟩
    · right
      rw [hyi] at e1
      exact ⟨_, s', e1, .inr ⟨cl, m, rv, rfl, hQ⟩⟩
  have hh0 : hashGet S0.heap a = some (es, d, m) := hashGet_of_eq hha0
  have hreadI : ∀ i (hi : i < F.length) s, I i s →
      ∃ es' d' m', hashGet s.heap a = some (es', d', m') ∧ es'.length = F.length ∧ es'[i]? = some F[i] := by
    rintro i hi s ⟨_, _, ⟨E, F', E2, H1, t, q, -, -, -, -, -, -, -, -, hH, -, -, -, -, -, hJ⟩, -⟩
    obtain ⟨es', d', m', hg, hl', hz⟩ := hread i hi _ hJ
    exact ⟨es', d', m', by rw [show s.heap = H1 ++ t from hH]; exact hashGet_append_left hg, hl', hz⟩
  rcases each_assoc_mut (mode := c.mode) (bound := c.fuel) (st := S0)
      (blk := fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE)).run ws ctx s) I Q' hh0
      hlen hreadI hstep hfuel h0 with ⟨s', e, hI⟩ | ⟨e, s', e2, hq⟩
  · rw [show enumAssocEach = "%each_assoc" from rfl] at e
    obtain ⟨zs, hzl, ⟨E, F', E2, H1, t, q, hF, -, -, -, -, -, -, hself, hH, -, -, -, -, -, hJ⟩, hu', -⟩ := hI
    simp only [List.cons.injEq] at hF
    obtain ⟨hE, hFr⟩ := hF
    erw [e]
    have hs0 : List.lookup "self" s'.env = some (.ref "Hash" a) := by rw [hE]; exact hself
    obtain ⟨-, hb1, -⟩ := hashIterSet_upd (f := (· - 1)) (a := a) (s := s')
    rw [hb1]
    simp only [hs0]
    refine ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, { s' with env := st.env }, rfl, ?_, ?_⟩⟩
    · have h1 := hJe _ _ st.env (hJh _ _ t hJ)
      simp only at hH
      rw [← hH, ← hFr] at h1
      exact h1
    · refine Eq.trans ?_ (hashIterSet_env _ _ s' st.env).symm
      rw [hb1]
  · rw [show enumAssocEach = "%each_assoc" from rfl] at e2
    erw [e2]
    rcases hq with ⟨d0, w, rfl, hQ⟩ | ⟨cl, m0, rv, rfl, hQ⟩
    · exact ⟨_, _, rfl, .inr ⟨_, rfl, s', by simpa using hQ s'.env, rfl⟩⟩
    · exact ⟨_, _, rfl, .inr ⟨_, rfl, s', by simpa using hQ s'.env, rfl⟩⟩

/-- **Hash の `each_cons(n) { ... }`（回しているあいだだけ Hash の番地を書き換える形）**: 番地 `a` の Hash（組の列 `es`）の
`each_cons(n)`（`0 < n < 2^62`）は、組の配列の長さ `n` の窓を、呼び出しの前のヒープ `h` より後ろの新しい配列にして順に渡す
（`assocConsR es n h.length`）。回しているあいだだけ Hash の番地 `a` を書き換え、終わったら戻す。ブロックは成功して進むか、`break` か
例外で抜けてよい。利用者のブロックは Hash と、呼び出しの後に作った番地を書き換えない。`hash_each_cons_mut` の、Hash を書き換えない場合。 例外で抜けたあとも Hash の番地が戻る（`ChunkStopsETX`。docs/decisions/2026-12-09-pred-exc-restore.md）。
どの窓も回している最中（数が 0 でない）に渡す（`HashIterAt`。docs/decisions/2026-12-10-hash-slice-cons-inner-add.md）。 -/
theorem hash_each_cons_stopsETXI {B X : Prop} {W : Nat → Prop} {ms : Methods} {k n a : Nat} {es : List (Value × Value)} {d : Value}
    {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (haW : ¬ W a) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hh : hashGet h a = some (es, d, m)) :
    ChunkStopsETX B X W (· = a) (fun y s => table ms (k + 3) (blockName "Hash#each_cons") [.ref "Hash" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (es.length + 1 - n)
      (fun j H v => assocConsR es n h.length j H v ∧ HashIterAt H a es d True) := by
  intro Y st J Q _ hst hJe hJT hQT hJ0 hY
  have hal : a < h.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hha : hashGet st.heap a = some (es, d, m) := hashGet_upd hst haW hh
  have hsl : a < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hha)).1
  let Wa : Nat → Prop := fun j => W j ∨ j = a
  let J' : Nat → St → Prop := fun i s => J i s ∧ HeapUpd Wa h s.heap ∧ hashGet s.heap a = some (es, d, m + 1)
  let Q' : Error → St → Prop := fun e s => Q e s ∧
    (B → ∀ d0 w, e = .brkOut d0 w → HeapUpd Wa h s.heap ∧ hashGet s.heap a = some (es, d, m + 1)) ∧
    (X → ∀ cl m0 rv, e = .exc cl m0 rv → HeapUpd Wa h s.heap ∧ hashGet s.heap a = some (es, d, m + 1))
  obtain ⟨r, s', hrun, hcase⟩ := hash_each_cons_mut (F := es) (k := k) (c := c) hms hn hn' hfuel rfl hal hWt Y st J' Q' hst hha
    (fun i s e hJ => ⟨hJe i s e hJ.1, hJ.2.1, hJ.2.2⟩)
    (fun i s t hJ => ⟨hJT i s _ hJ.1 (HeapUpd.append _ _ _), hJ.2.1.trans (HeapUpd.append _ _ _), hashGet_append_left hJ.2.2⟩)
    ⟨by simpa using hJT 0 st _ hJ0 (HeapUpd.set (W := fun x => x = a) rfl _),
      (hst.mono fun _ h => .inl h).trans (HeapUpd.set (W := Wa) (.inr rfl) _), by simp [hashGet, hsl]⟩
    (fun i hi s hJ => ⟨es, d, m + 1, hJ.2.2, rfl, List.getElem?_eq_getElem hi⟩)
    (by
      intro i hi s v ⟨hJ, hu, hg⟩ hu2 hR
      rcases hY i hi s v hJ hu2 ⟨hR, m + 1, hg, fun _ => Nat.succ_ne_zero m⟩ with
        ⟨v', s', a1, a2, a3, a4⟩ | ⟨d0, w0, s', a1, a2, hB, a3⟩ | ⟨cl, m0, rv, s', a1, hX, a3⟩
      · exact .inl ⟨v', s', a1, a2, a3, a4, hu.trans (a3.mono fun _ h => .inl h), hashGet_upd a3 haW hg⟩
      · exact .inr (.inl ⟨d0, w0, s', a1, a2, fun E => ⟨a3 E, fun hb _ _ _ =>
          ⟨hu.trans ((hB hb).mono fun _ h => .inl h), hashGet_upd (hB hb) haW hg⟩, fun _ _ _ _ h => by cases h⟩⟩)
      · exact .inr (.inr ⟨cl, m0, rv, s', a1, fun E => ⟨a3 E, (fun _ _ _ h => by cases h), fun hx _ _ _ _ =>
          ⟨hu.trans ((hX hx).mono fun _ h => .inl h), hashGet_upd (hX hx) haW hg⟩⟩⟩))
  refine ⟨r, s', hrun, ?_⟩
  rcases hcase with ⟨v', s1, hr, henv, ⟨hJ, hu, hg⟩, rfl⟩ | ⟨e, s1, hr, ⟨hQ, hB, hX⟩, rfl⟩
  · rw [hashIterSet_heap (heap_of_hashGet hg)]
    exact .inl ⟨v', hr, henv, heapUpd_set_back (hu.mono fun _ h => .inl h) (heap_of_hashGet hh),
      hJT _ _ _ hJ (HeapUpd.set (W := fun x => x = a) rfl _)⟩
  · obtain ⟨hb2, hb1, hb3⟩ := hashIterSet_upd (f := (· - 1)) (a := a) (s := s1)
    refine .inr ⟨e, hr, by rw [hb1]; exact hQT _ _ _ hQ hb2 hb3, fun hb d0 w he => ?_, fun hx cl m0 rv he => ?_⟩
    · obtain ⟨hu, hg⟩ := hB hb d0 w he
      rw [hashIterSet_heap (heap_of_hashGet hg)]
      exact heapUpd_set_back (hu.mono fun _ h => .inl h) (heap_of_hashGet hh)
    · obtain ⟨hu, hg⟩ := hX hx cl m0 rv he
      rw [hashIterSet_heap (heap_of_hashGet hg)]
      exact heapUpd_set_back (hu.mono fun _ h => .inl h) (heap_of_hashGet hh)

/-- `hash_each_cons_stopsETXI` から、渡すときに Hash が回っている最中であることを忘れた形（`chunkStopsETX_mono_R`）。 -/
theorem hash_each_cons_stopsETXH {B X : Prop} {W : Nat → Prop} {ms : Methods} {k n a : Nat} {es : List (Value × Value)} {d : Value}
    {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (haW : ¬ W a) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hh : hashGet h a = some (es, d, m)) :
    ChunkStopsETX B X W (· = a) (fun y s => table ms (k + 3) (blockName "Hash#each_cons") [.ref "Hash" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (es.length + 1 - n)
      (fun j H v => assocConsR es n h.length j H v ∧ HashHas H a es d) :=
  chunkStopsETX_mono_R (fun _ _ _ hr => ⟨hr.1, hr.2.has⟩) (hash_each_cons_stopsETXI hms hn hn' hfuel haW hWt hh)

/-- `hash_each_cons_stopsETXH` から、渡すときの Hash の中身（`HashHas`）を忘れた形（`chunkStopsETX_mono_R`）。 -/
theorem hash_each_cons_stopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k n a : Nat} {es : List (Value × Value)} {d : Value}
    {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (haW : ¬ W a) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hh : hashGet h a = some (es, d, m)) :
    ChunkStopsETX B X W (· = a) (fun y s => table ms (k + 3) (blockName "Hash#each_cons") [.ref "Hash" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (es.length + 1 - n) (assocConsR es n h.length) :=
  chunkStopsETX_mono_R (fun _ _ _ hr => hr.1) (hash_each_cons_stopsETXH hms hn hn' hfuel haW hWt hh)

/-- `hash_each_cons_stopsETXH` の `break`・例外のあとの性質を使わない形（`B`・`X` が偽）。ブロックは渡された窓のほかに、
受け手の Hash の組 `es` と既定値 `d` を読める（`HashHas`）。 -/
theorem hash_each_cons_stopsETH {W : Nat → Prop} {ms : Methods} {k n a : Nat} {es : List (Value × Value)} {d : Value}
    {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (haW : ¬ W a) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hh : hashGet h a = some (es, d, m)) :
    ChunkStopsET W (· = a) (fun y s => table ms (k + 3) (blockName "Hash#each_cons") [.ref "Hash" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (es.length + 1 - n)
      (fun j H v => assocConsR es n h.length j H v ∧ HashHas H a es d) :=
  chunkStopsET_of_B (chunkStopsETB_of_X (hash_each_cons_stopsETXH hms hn hn' hfuel haW hWt hh))

/-- `hash_each_cons_stopsETX` の `X` が偽の場合（`chunkStopsETB_of_X`）。 -/
theorem hash_each_cons_stopsETB {B : Prop} {W : Nat → Prop} {ms : Methods} {k n a : Nat} {es : List (Value × Value)} {d : Value}
    {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (haW : ¬ W a) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hh : hashGet h a = some (es, d, m)) :
    ChunkStopsETB B W (· = a) (fun y s => table ms (k + 3) (blockName "Hash#each_cons") [.ref "Hash" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (es.length + 1 - n) (assocConsR es n h.length) :=
  chunkStopsETB_of_X (hash_each_cons_stopsETX hms hn hn' hfuel haW hWt hh)

/-- `hash_each_cons_stopsETB` の `B` が偽の場合（`chunkStopsET_of_B`）。 -/
theorem hash_each_cons_stopsET {W : Nat → Prop} {ms : Methods} {k n a : Nat} {es : List (Value × Value)} {d : Value}
    {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (haW : ¬ W a) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hh : hashGet h a = some (es, d, m)) :
    ChunkStopsET W (· = a) (fun y s => table ms (k + 3) (blockName "Hash#each_cons") [.ref "Hash" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (es.length + 1 - n) (assocConsR es n h.length) :=
  chunkStopsET_of_B (hash_each_cons_stopsETB hms hn hn' hfuel haW hWt hh)

theorem builtinEnumTarget_hashEachCons : ∃ E, builtinEnumTarget? "Hash#each_cons" =
    some (enumMethod "Hash" "each_cons" [cmpA] [] (enumSizeArgE "each_cons" "invalid size"
      (.ite .blockGiven E (enumrNewE "each_cons" (.var cmpA)))), false) ∧ E.hasProcRet = false :=
  ⟨_, by with_unfolding_all rfl, by with_unfolding_all decide⟩

/-- **ブロックなしの `h.each_cons(n)`**（`0 < n < 2^62`）は、ヒープの末尾に、受け手の Hash と `each_cons` と `n` を覚えた
Enumerator を作る（`range_each_cons_enumr` の Hash 版）。 -/
theorem hash_each_cons_enumr {ms : Methods} {k a : Nat} {c : Ctx} {st : St} {n : Int}
    (hms : EnumrFree ms) (hr : NoDef ms "Hash#each_cons") (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Hash" a) "each_cons" [.int n] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .ref "Hash" a ∧
      Env.lookup fs enumrMeth = .sym "each_cons" ∧ Env.lookup fs enumrArg = .int n := by
  obtain ⟨E, ht, hE⟩ := builtinEnumTarget_hashEachCons
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hpr : (enumSizeArgE "each_cons" "invalid size" (.ite .blockGiven E (enumrNewE "each_cons" (.var cmpA)))).hasProcRet
      = false := by
    simp [enumSizeArgE, numNotIntE, outOfModelE, Expr.hasProcRet, Expr.hasProcRetList, hE, enumrNewE, argErrE]
  have hlt : ¬ (4611686018427387904 : Int) ≤ n := by omega
  have hle : ¬ n ≤ 0 := by omega
  have hfb : enumFallback "Hash" "each_cons" false = true := by decide
  simp [dispatch, dispatchO, hfb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, ht, invokeBuiltinO, invokeDefO, enumMethod]
  simp only [hpr, withHomeO_false]
  simp [hlt, hle, enumSizeArgE, numNotIntE, argErrE, enumrNewE, denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey,
    denoteArgs_cons, denoteArgs_nil, newObj, ctorName, methodKey, symLit, cmpA, var, isAVH, isAV, Value.className,
    classAncestors, objectTail, reservedClassNames, evalBinOp_le, Env.lookup]
  simp only [table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup, catchRetO]

/-- 番地 `b` の Enumerator が、Hash の `each_cons(n)` を覚えていれば、その `%each_pack` は、受けた値をそのまま `yield` する
ブロックをつけて Hash の `each_cons(n)` を呼ぶ。 -/
theorem hash_cons_pack_unfold {ms : Methods} {k b a : Nat} {n : Int} {fs : List (String × Value)}
    {c : Ctx} {Y : Blk} {st : St} (hms0 : NoDef ms "Enumerator#%each_pack&") (hf : fieldsGet st.heap b = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a) (hmeth : Env.lookup fs enumrMeth = .sym "each_cons")
    (harg : Env.lookup fs enumrArg = .int n) :
    table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some Y } st =
      blockCallEnd st.env (callBlockO (table ms (k + 3) (blockName "Hash#each_cons") [.ref "Hash" a, .int n]
        { c with blk := some (fwdBlk (table ms (k + 3)) c [enumX, enumY] Y) })
        { st with env := [("%block", .bool true), ("self", .ref "Enumerator" b)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms0
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs : caseSelect c.mode (Value.sym "each_cons") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 11 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 11 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[11]'_ = enumrCallE true ("each_cons", true, false) from rfl,
    denote_enumrCallE_each_cons _ rfl hf hrecv (by decide)]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg,
    denoteArgs_cons, denoteArgs_nil, List.lookup]
  rw [sendBlock_hash_enum _ _ (by decide)]
  rfl


/-! ## Enumerator の `%each_pack` と `with_index(o).reverse_each` -/

/-- **Hash の `each_slice(n)` の Enumerator の `%each_pack`（回しているあいだだけ Hash の番地を書き換える形）**: 番地 `b` の
Enumerator が番地 `a` の Hash（組の列 `es`）の `each_slice(n)`（`0 < n < 2^62`）を覚えていれば、その `%each_pack` は `i` 回目に、
番地 `h.length` 以上の新しい配列で、中身が `es` の `i` 番目の区切りの組の配列であるもの（`assocSliceR`）を渡す。ブロックは成功して
進むか、`break` か例外で抜けてよい。ブロックは Enumerator `b` と Hash `a` と、呼び出しの後に作った番地を書き換えない。 -/
theorem hash_slice_enumr_chunkStopsETXH {B X : Prop} {W : Nat → Prop} {ms : Methods} {k b a n : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_slice&") (hbW : ¬ W b) (haW : ¬ W a)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h a = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ChunkStopsETX B X W (· = a) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun _ => True) h (sliceLen es.length n)
      (fun j H v => assocSliceR es n h.length j H v ∧ HashHas H a es d) :=
  chunkStopsETX_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    (hash_each_slice_stopsETXH (k := k) hms1 hn hn' hfuel haW hWt hh)
    (fun Y st _ hst => hash_slice_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth harg) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-- `hash_slice_enumr_chunkStopsETXH` から、渡すときの Hash の中身（`HashHas`）を忘れた形（`chunkStopsETX_mono_R`）。 -/
theorem hash_slice_enumr_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k b a n : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_slice&") (hbW : ¬ W b) (haW : ¬ W a)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h a = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ChunkStopsETX B X W (· = a) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun _ => True) h (sliceLen es.length n) (assocSliceR es n h.length) :=
  chunkStopsETX_mono_R (fun _ _ _ hr => hr.1) (hash_slice_enumr_chunkStopsETXH hms0 hms1 hbW haW hWt hf hrecv hmeth harg hh hn hn' hfuel)

/-- `hash_slice_enumr_chunkStopsETXH` の `break`・例外のあとの性質を使わない形（`B`・`X` が偽）。ブロックは渡された値のほかに、受け手の Hash の組 `es` と
既定値 `d` を読める（`HashHas`）。 -/
theorem hash_slice_enumr_chunkStopsETH {W : Nat → Prop} {ms : Methods} {k b a n : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_slice&") (hbW : ¬ W b) (haW : ¬ W a)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h a = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ChunkStopsET W (· = a) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun _ => True) h (sliceLen es.length n)
      (fun j H v => assocSliceR es n h.length j H v ∧ HashHas H a es d) :=
  chunkStopsET_of_B (chunkStopsETB_of_X (hash_slice_enumr_chunkStopsETXH hms0 hms1 hbW haW hWt hf hrecv hmeth harg hh hn hn' hfuel))

/-- `hash_slice_enumr_chunkStopsETX` の `X` が偽の場合（`break` のあとだけ Hash の番地が戻る形）。 -/
theorem hash_slice_enumr_chunkStopsETB {B : Prop} {W : Nat → Prop} {ms : Methods} {k b a n : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_slice&") (hbW : ¬ W b) (haW : ¬ W a)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h a = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ChunkStopsETB B W (· = a) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun _ => True) h (sliceLen es.length n) (assocSliceR es n h.length) :=
  chunkStopsETB_of_X (hash_slice_enumr_chunkStopsETX hms0 hms1 hbW haW hWt hf hrecv hmeth harg hh hn hn' hfuel)

/-- `hash_slice_enumr_chunkStopsETB` の `B` が偽の場合。 -/
theorem hash_slice_enumr_chunkStopsET {W : Nat → Prop} {ms : Methods} {k b a n : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_slice&") (hbW : ¬ W b) (haW : ¬ W a)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h a = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ChunkStopsET W (· = a) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun _ => True) h (sliceLen es.length n) (assocSliceR es n h.length) :=
  chunkStopsET_of_B (hash_slice_enumr_chunkStopsETB hms0 hms1 hbW haW hWt hf hrecv hmeth harg hh hn hn' hfuel)

/-- **Hash の `each_cons(n)` の Enumerator の `%each_pack`（回しているあいだだけ Hash の番地を書き換える形）**:
`hash_slice_enumr_chunkStopsET` の `each_cons` 版。`i` 回目に渡すのは、`es` の `i` 番目から `n` 個の組の配列（`assocConsR`）。 -/
theorem hash_cons_enumr_chunkStopsETXH {B X : Prop} {W : Nat → Prop} {ms : Methods} {k b a n : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_cons&") (hbW : ¬ W b) (haW : ¬ W a)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h a = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ChunkStopsETX B X W (· = a) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun _ => True) h (es.length + 1 - n)
      (fun j H v => assocConsR es n h.length j H v ∧ HashHas H a es d) :=
  chunkStopsETX_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    (hash_each_cons_stopsETXH (k := k) hms1 hn hn' hfuel haW hWt hh)
    (fun Y st _ hst => hash_cons_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth harg) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-- `hash_cons_enumr_chunkStopsETXH` から、渡すときの Hash の中身（`HashHas`）を忘れた形（`chunkStopsETX_mono_R`）。 -/
theorem hash_cons_enumr_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k b a n : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_cons&") (hbW : ¬ W b) (haW : ¬ W a)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h a = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ChunkStopsETX B X W (· = a) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun _ => True) h (es.length + 1 - n) (assocConsR es n h.length) :=
  chunkStopsETX_mono_R (fun _ _ _ hr => hr.1) (hash_cons_enumr_chunkStopsETXH hms0 hms1 hbW haW hWt hf hrecv hmeth harg hh hn hn' hfuel)

/-- `hash_cons_enumr_chunkStopsETXH` の `break`・例外のあとの性質を使わない形（`B`・`X` が偽）。ブロックは渡された値のほかに、受け手の Hash の組 `es` と
既定値 `d` を読める（`HashHas`）。 -/
theorem hash_cons_enumr_chunkStopsETH {W : Nat → Prop} {ms : Methods} {k b a n : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_cons&") (hbW : ¬ W b) (haW : ¬ W a)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h a = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ChunkStopsET W (· = a) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun _ => True) h (es.length + 1 - n)
      (fun j H v => assocConsR es n h.length j H v ∧ HashHas H a es d) :=
  chunkStopsET_of_B (chunkStopsETB_of_X (hash_cons_enumr_chunkStopsETXH hms0 hms1 hbW haW hWt hf hrecv hmeth harg hh hn hn' hfuel))

/-- `hash_cons_enumr_chunkStopsETX` の `X` が偽の場合（`break` のあとだけ Hash の番地が戻る形）。 -/
theorem hash_cons_enumr_chunkStopsETB {B : Prop} {W : Nat → Prop} {ms : Methods} {k b a n : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_cons&") (hbW : ¬ W b) (haW : ¬ W a)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h a = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ChunkStopsETB B W (· = a) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun _ => True) h (es.length + 1 - n) (assocConsR es n h.length) :=
  chunkStopsETB_of_X (hash_cons_enumr_chunkStopsETX hms0 hms1 hbW haW hWt hf hrecv hmeth harg hh hn hn' hfuel)

/-- `hash_cons_enumr_chunkStopsETB` の `B` が偽の場合。 -/
theorem hash_cons_enumr_chunkStopsET {W : Nat → Prop} {ms : Methods} {k b a n : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_cons&") (hbW : ¬ W b) (haW : ¬ W a)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h a = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ChunkStopsET W (· = a) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun _ => True) h (es.length + 1 - n) (assocConsR es n h.length) :=
  chunkStopsET_of_B (hash_cons_enumr_chunkStopsETB hms0 hms1 hbW haW hWt hf hrecv hmeth harg hh hn hn' hfuel)

/-- **Hash の `each_slice(n)` の `with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形）**:
番地 `a` の Enumerator が番地 `b` の Enumerator の `with_index(o)` を覚え、`b` が番地 `ha` の Hash（組の列 `es`）の `each_slice(n)`
（`0 < n < 2^62`）を覚えていれば、ヒープの長さが `L` の状態から呼んだ `a` の `reverse_each { ... }` は、`i` 回目に番地 `L + 1` 以上の
組の配列 `[x, o + (S - 1 - i)]` を渡す（`S` は区切りの数 `sliceLen es.length n`。`x` は番地 `L + 1` 以上の配列で、中身は `es` の
`S - 1 - i` 番目の区切りの組の配列）。ブロックは成功して進むか、`break` か例外で抜けてよい。ブロックが書き換えてよい番地 `W` は、
呼び出しより後ろで `L` より前にあること。区切りを集めるあいだだけ Hash の番地を書き換えるが、ブロックに渡すときには戻っている。 -/
theorem hash_slice_wi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b ha L n : Nat} {o : Int}
    {fs : List (String × Value)} {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hsl : NoDef ms "Hash#each_slice&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hwr : WiRecv h a b o)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" ha)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h ha = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : es.length < c.fuel) (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ sliceLen es.length n → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 7) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h (sliceLen es.length n)
      (revR (sliceLen es.length n) (wiR (assocSliceR es n (L + 1)) o (L + 1))) := by
  have hbl := fieldsGet_lt hf
  have hal : ha < h.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hSL : sliceLen es.length n ≤ es.length := sliceLen_le hn
  have hlt : ∀ {q}, q < h.length → ¬ (W q ∨ q = L) :=
    fun hq hw => hw.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)
  refine wi_reverse_each_stopsELRT (k := k + 2) (T := (· = ha)) (Pb := fun _ => True) hms hwi hrev hW hL hwr
    (fun j hj hw => by subst hj; have := (hW _ hw).1; omega) (fun j hj => by subst hj; exact hal)
    (fun H hu hH => ⟨trivial, ?_⟩) assocSliceR_mono
    (fun _ _ _ _ hr hu => assocSliceR_stab (fun j hj => by
        rcases hj with (hw | hw) | hw
        · have := (hW j hw).2; omega
        · omega
        · omega) hr hu) (by omega) (hmode.imp id (fun h => by omega)) hfit
  have hin := hash_slice_enumr_chunkStopsET (W := fun j => W j ∨ j = L) (k := k) (c := c) (hms _ (by decide)) hsl
    (hlt hbl) (hlt hal) (fun j hj hw => hw.elim (fun hw => by have := (hW j hw).2; omega) (fun h => by omega))
    (hu.fieldsGet (hlt hbl) hf) hrecv hmeth harg (hashGet_upd hu (hlt hal) hh) hn hn' hfuel
  rw [hH] at hin
  exact hin

/-- **Hash の `each_cons(n)` の `with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形）**:
`hash_slice_wi_reverse_each_stopsE` の `each_cons` 版。窓の数は `es.length + 1 - n` で、`x` の中身は `es` の `S - 1 - i` 番目から
`n` 個の組の配列。 -/
theorem hash_cons_wi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b ha L n : Nat} {o : Int}
    {fs : List (String × Value)} {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hcs : NoDef ms "Hash#each_cons&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hwr : WiRecv h a b o)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" ha)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h ha = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : es.length < c.fuel) (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ es.length + 1 - n → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 7) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h (es.length + 1 - n)
      (revR (es.length + 1 - n) (wiR (assocConsR es n (L + 1)) o (L + 1))) := by
  have hbl := fieldsGet_lt hf
  have hal : ha < h.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hlt : ∀ {q}, q < h.length → ¬ (W q ∨ q = L) :=
    fun hq hw => hw.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)
  refine wi_reverse_each_stopsELRT (k := k + 2) (T := (· = ha)) (Pb := fun _ => True) hms hwi hrev hW hL hwr
    (fun j hj hw => by subst hj; have := (hW _ hw).1; omega) (fun j hj => by subst hj; exact hal)
    (fun H hu hH => ⟨trivial, ?_⟩) assocConsR_mono
    (fun _ _ _ _ hr hu => assocConsR_stab (fun j hj => by
        rcases hj with (hw | hw) | hw
        · have := (hW j hw).2; omega
        · omega
        · omega) hr hu) (by omega) (hmode.imp id (fun h => by omega)) hfit
  have hin := hash_cons_enumr_chunkStopsET (W := fun j => W j ∨ j = L) (k := k) (c := c) (hms _ (by decide)) hcs
    (hlt hbl) (hlt hal) (fun j hj hw => hw.elim (fun hw => by have := (hW j hw).2; omega) (fun h => by omega))
    (hu.fieldsGet (hlt hbl) hf) hrecv hmeth harg (hashGet_upd hu (hlt hal) hh) hn hn' hfuel
  rw [hH] at hin
  exact hin

end SpinelSem
