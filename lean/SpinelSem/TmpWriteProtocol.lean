import SpinelSem.YieldProtocol

/-!
# 回しているあいだだけ書き換えて、終わったら戻す番地つきの約束

docs/decisions/2026-12-08-hash-tmp-write.md。Hash の `each`（`%each_assoc`）は、回し始める前に Hash の「動いている `each` の数」を
1つ増やし、終わったら（`break`・例外で抜けても）1つ減らす（`hashIterSet`。CRuby の `hash_foreach_ensure`）。この書き換えは
呼び出しより前からある番地（Hash の番地）なので、`ChunkStopsW`・`ChunkStopsE` の「ブロックに値を渡すときのヒープは、呼び出しの前の
ヒープから `W` の番地だけを書き換えたもの」に乗らない。`W` に Hash の番地を入れると、呼び出しが終わったあとも書き換わったかもしれない
ことになり、包む側（`reverse_each` が値を集める不変条件「ヒープは呼び出しの前のヒープの末尾に足しただけ」）が崩れる。

そこで、回しているあいだだけ書き換えてよい番地の集まり `T` を約束に足す。

- ブロックに値を渡すときのヒープは、呼び出しの前のヒープ `h` から `W` と `T` の番地を書き換えたもの
- 呼び出しが終わったとき（正常に終わったとき）のヒープは、`h` から `W` の番地だけを書き換えたもの（`T` は戻っている）
- 呼ぶ側の不変条件 `J` は `T` の番地の書き換えとヒープの末尾への追加で、抜けたときの性質 `Q` は `T` の番地の書き換えで崩れないこと
  （`Q` はヒープの長さを変えない書き換えだけでよいので、`T` が空なら何も要らない。`chunkStopsE_of_ET`）

ブロックに渡す値はヒープの関係 `R`（Hash なら、組ごとに新しく作る配列 `[k, v]` の中身）で言う。

- `ChunkStopsWT`・`ChunkStopsET`: `ChunkStopsW`・`ChunkStopsE` に `T` を足した形
- `chunkStopsWT_of_ET`: 例外で抜けてよい形から `break` だけの形
- `chunkStopsWT_of_W`・`chunkStopsET_of_E`: `T` が空なら `ChunkStopsW`・`ChunkStopsE` から従う（`T` のない約束を `T` つきの補題に渡すのに使う）
- `chunkStopsE_of_ET`: 逆向き（`T` つきの補題から `T` のない補題を系として出すのに使う）
-/

namespace SpinelSem

/-- **回しているあいだだけ `T` の番地を書き換える `ChunkStopsW`**: ブロックに値を渡すときのヒープは `h` から `W` と `T` の番地を
書き換えたもの、正常に終わったときのヒープは `h` から `W` の番地だけを書き換えたもの。`J` は `T` の番地の書き換えとヒープの
末尾への追加（`HeapUpd T`）で、`Q` は長さを変えない `T` の番地の書き換えで崩れないこと。 -/
def ChunkStopsWT (W T : Nat → Prop) (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat)
    (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), P st → HeapUpd W h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (H : Heap), J i s → HeapUpd T s.heap H → J i { s with heap := H }) →
    (∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → HeapUpd (fun j => W j ∨ T j) h s.heap → R i s.heap v →
      (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E })) →
    ∃ r s', run y st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s') ∨ (∃ e, r = .error e ∧ Q e s'))

/-- **回しているあいだだけ `T` の番地を書き換える `ChunkStopsE`**: `ChunkStopsWT` の、ブロックが例外で抜けてもよい形。 -/
def ChunkStopsET (W T : Nat → Prop) (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat)
    (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), P st → HeapUpd W h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (H : Heap), J i s → HeapUpd T s.heap H → J i { s with heap := H }) →
    (∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → HeapUpd (fun j => W j ∨ T j) h s.heap → R i s.heap v →
      (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) →
    ∃ r s', run y st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s') ∨ (∃ e, r = .error e ∧ Q e s'))

/-- 例外で抜けてよい形 `ChunkStopsET` から、`break` だけで抜ける形 `ChunkStopsWT` が従う。 -/
theorem chunkStopsWT_of_ET {W T : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hc : ChunkStopsET W T run P h n R) : ChunkStopsWT W T run P h n R :=
  fun y st J Q hP hst hJe hJT hQT hJ0 hy =>
    hc y st J Q hP hst hJe hJT hQT hJ0 (fun i hi s v hJ hu hR => (hy i hi s v hJ hu hR).imp id .inl)

/-- 書き換えて戻す番地がない（`T` が空の）`ChunkStopsWT` は、`ChunkStopsW` から従う。 -/
theorem chunkStopsWT_of_W {W : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hc : ChunkStopsW W run P h n R) : ChunkStopsWT W (fun _ => False) run P h n R :=
  fun y st J Q hP hst hJe hJT _ hJ0 hy =>
    hc y st J Q hP hst hJe (fun i s t hJ => hJT i s (s.heap ++ t) hJ (HeapUpd.append _ _ _)) hJ0
      (fun i hi s v hJ hu hR => hy i hi s v hJ (hu.mono fun _ h => .inl h) hR)

/-- 書き換えて戻す番地がない（`T` が空の）`ChunkStopsET` は、`ChunkStopsE` から従う。 -/
theorem chunkStopsET_of_E {W : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hc : ChunkStopsE W run P h n R) : ChunkStopsET W (fun _ => False) run P h n R :=
  fun y st J Q hP hst hJe hJT _ hJ0 hy =>
    hc y st J Q hP hst hJe (fun i s t hJ => hJT i s (s.heap ++ t) hJ (HeapUpd.append _ _ _)) hJ0
      (fun i hi s v hJ hu hR => hy i hi s v hJ (hu.mono fun _ h => .inl h) hR)

/-- 書き換えて戻す番地がない（`T` が空の）`ChunkStopsET` から `ChunkStopsE` が従う（`chunkStopsET_of_E` の逆）。`T` つきの補題から、
`T` のない補題を系として出すのに使う。 -/
theorem chunkStopsE_of_ET {W : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hc : ChunkStopsET W (fun _ => False) run P h n R) : ChunkStopsE W run P h n R :=
  fun y st J Q hP hst hJe hJh hJ0 hy =>
    hc y st J Q hP hst hJe (fun i s H hJ hu => by obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu; exact hJh i s t hJ)
      (fun e s H hQ hu hl => by
        obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu
        obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
        simpa using hQ) hJ0
      (fun i hi s v hJ hu hR => hy i hi s v hJ (hu.mono fun _ h => h.elim id False.elim) hR)

/-- **起点のヒープを呼ぶときのヒープに取り直す**（`chunkStopsE_rebase` の `T` つきの形）。 -/
theorem chunkStopsET_rebase {W T : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop}
    (hr : ∀ st, P st → HeapUpd W h st.heap → ChunkStopsET W T run (fun s => s = st) st.heap n R) :
    ChunkStopsET W T run P h n R := by
  intro y st J Q hP hst hJe hJT hQT hJ0 hy
  obtain ⟨r, s', h1, hc⟩ := hr st hP hst y st J Q rfl (HeapUpd.refl _ _) hJe hJT hQT hJ0
    (fun i hi s v hJ hu hR => hy i hi s v hJ ((hst.mono fun _ h => .inl h).trans hu) hR)
  exact ⟨r, s', h1, hc.imp (fun ⟨v', h1, h2, h3, h4⟩ => ⟨v', h1, h2, hst.trans h3, h4⟩) id⟩

/-- `T` の番地だけを書き換えたヒープ `H` は、`T` が呼び出しの前のヒープ `h0` の中にあり、`W` と重ならず、
`h0` から `W` だけを書き換えた `H` と、`h0` から `W` だけを書き換えた `H0` を比べるとき、`H0` の長さまでは `H0` と同じ。
`reverse_each` が値を集め終えたとき、ヒープが「呼び出しの前のヒープの末尾に足しただけ」に戻っていることを出すのに使う。 -/
theorem heapUpd_restore {W T : Nat → Prop} {h0 H0 H : Heap} (hTW : ∀ j, T j → ¬ W j) (hTl : ∀ j, T j → j < h0.length)
    (h1 : HeapUpd W h0 H0) (h2 : HeapUpd T H0 H) (h3 : HeapUpd W h0 H) : ∃ t, H = H0 ++ t := by
  apply heapUpd_false_iff.1
  refine ⟨h2.1, fun i hi _ => ?_⟩
  by_cases hT : T i
  · have hil := hTl i hT
    rw [h3.2 i hil (hTW i hT), h1.2 i hil (hTW i hT)]
  · exact h2.2 i hi hT

/-- 番地 `L` 以降だけを書き換えても、`L` より前の番地は変わらない（`HeapUpd` の形）。 -/
theorem HeapUpd.set_ge {W : Nat → Prop} {H0 H : Heap} {j : Nat} (o : HeapObj) (hj : H0.length ≤ j) (h : HeapUpd W H0 H) :
    HeapUpd W H0 (H.set j o) :=
  ⟨by simpa using h.1, fun q hq hw => by rw [List.getElem?_set_ne (by omega)]; exact h.2 q hq hw⟩

end SpinelSem
