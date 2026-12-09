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
- `ChunkStopsETB`: `break` で抜けたあとも `T` が戻る形（docs/decisions/2026-12-09-tmp-write-break-restore.md）。ブロックが `break` で
  抜けるときも `W` だけを書き換えるなら、止まったときのヒープも `h` から `W` だけを書き換えたもの。`chunkStopsET_of_B` で元の形に戻る
- `chunkStopsETB_fwd`・`chunkStopsETB_layer`: 受け渡しの段の `ChunkStopsETB` 版（docs/decisions/2026-12-09-hash-break-restore.md）。
  `chunkStopsET_fwd`・`chunkStopsET_layer` はその系
- `ChunkStopsETX`: 例外で抜けたあとも `T` が戻る形（docs/decisions/2026-12-09-tmp-write-exc-restore.md）。`break` の `B` に、
  例外の `X` を足した。`chunkStopsETB_of_X`・`chunkStopsETX_of_B` で `X` が偽の形と `ChunkStopsETB` が行き来する
- `chunkStopsETX_fwd`・`chunkStopsETX_layer`: 受け渡しの段の `ChunkStopsETX` 版（docs/decisions/2026-12-09-pred-exc-restore.md）。
  `chunkStopsETB_fwd`・`chunkStopsETB_layer` はその系
- `chunkStopsETX_mono_R`: 渡す値の関係 `R` を弱める（`R` を強めた補題から、元の `R` の補題を系として出すのに使う）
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

/-- **`break` で抜けたあとも `T` が戻る `ChunkStopsET`**: `B` が成り立つなら、ブロックは `break` で抜けるときも `W` の番地だけを
書き換えると約束する代わりに、呼び出しが `break` で止まったときのヒープも `h` から `W` の番地だけを書き換えたもの（`T` は戻っている）。
`B` が偽なら `ChunkStopsET` と同じ（`chunkStopsET_of_B`）。 -/
def ChunkStopsETB (B : Prop) (W T : Nat → Prop) (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat)
    (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), P st → HeapUpd W h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (H : Heap), J i s → HeapUpd T s.heap H → J i { s with heap := H }) →
    (∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → HeapUpd (fun j => W j ∨ T j) h s.heap → R i s.heap v →
      (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) →
    ∃ r s', run y st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s') ∨
        (∃ e, r = .error e ∧ Q e s' ∧ (B → ∀ d w, e = .brkOut d w → HeapUpd W h s'.heap)))

/-- `B` が偽の `ChunkStopsETB` は `ChunkStopsET`。 -/
theorem chunkStopsET_of_B {W T : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hc : ChunkStopsETB False W T run P h n R) : ChunkStopsET W T run P h n R :=
  fun y st J Q hP hst hJe hJT hQT hJ0 hy => by
    obtain ⟨r, s', h1, hc⟩ := hc y st J Q hP hst hJe hJT hQT hJ0 (fun i hi s v hJ hu hR =>
      (hy i hi s v hJ hu hR).imp id (Or.imp (fun ⟨d, w, s', h1, h2, h3⟩ => ⟨d, w, s', h1, h2, False.elim, h3⟩) id))
    exact ⟨r, s', h1, hc.imp id fun ⟨e, h1, h2, _⟩ => ⟨e, h1, h2⟩⟩

/-- `ChunkStopsET` は `B` が偽の `ChunkStopsETB`（`chunkStopsET_of_B` の逆）。`B` つきの補題から、`B` のない補題を系として出すのに使う。 -/
theorem chunkStopsETB_of_ET {W T : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hc : ChunkStopsET W T run P h n R) : ChunkStopsETB False W T run P h n R :=
  fun y st J Q hP hst hJe hJT hQT hJ0 hy => by
    obtain ⟨r, s', h1, hc⟩ := hc y st J Q hP hst hJe hJT hQT hJ0 (fun i hi s v hJ hu hR =>
      (hy i hi s v hJ hu hR).imp id (Or.imp (fun ⟨d, w, s', h1, h2, _, h3⟩ => ⟨d, w, s', h1, h2, h3⟩) id))
    exact ⟨r, s', h1, hc.imp id fun ⟨e, h1, h2⟩ => ⟨e, h1, h2, False.elim⟩⟩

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

/-- **`break` でも例外でも、抜けたあとに `T` が戻る `ChunkStopsETB`**: `ChunkStopsETB B` に、例外についての `X` を足した形。
`X` が成り立つなら、ブロックは例外で抜けるときも `W` の番地だけを書き換えると約束する代わりに、呼び出しが例外で止まったときのヒープも
`h` から `W` の番地だけを書き換えたもの（`T` は戻っている。Hash の `each` は CRuby の `hash_foreach_ensure` と同じく、例外でも
「動いている `each` の数」を戻す）。`X` が偽なら `ChunkStopsETB B` と同じ（`chunkStopsETB_of_X`・`chunkStopsETX_of_B`）。 -/
def ChunkStopsETX (B X : Prop) (W T : Nat → Prop) (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat)
    (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), P st → HeapUpd W h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (H : Heap), J i s → HeapUpd T s.heap H → J i { s with heap := H }) →
    (∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → HeapUpd (fun j => W j ∨ T j) h s.heap → R i s.heap v →
      (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', y [v] s = (.error (.exc cl m rv), s') ∧ (X → HeapUpd W s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) →
    ∃ r s', run y st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s') ∨
        (∃ e, r = .error e ∧ Q e s' ∧ (B → ∀ d w, e = .brkOut d w → HeapUpd W h s'.heap) ∧
          (X → ∀ cl m rv, e = .exc cl m rv → HeapUpd W h s'.heap)))

/-- `X` が偽の `ChunkStopsETX` は `ChunkStopsETB`。 -/
theorem chunkStopsETB_of_X {B : Prop} {W T : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hc : ChunkStopsETX B False W T run P h n R) : ChunkStopsETB B W T run P h n R :=
  fun y st J Q hP hst hJe hJT hQT hJ0 hy => by
    obtain ⟨r, s', h1, hc⟩ := hc y st J Q hP hst hJe hJT hQT hJ0 (fun i hi s v hJ hu hR =>
      (hy i hi s v hJ hu hR).imp id (Or.imp id (fun ⟨cl, m, rv, s', h1, h3⟩ => ⟨cl, m, rv, s', h1, False.elim, h3⟩)))
    exact ⟨r, s', h1, hc.imp id fun ⟨e, h1, h2, h3, _⟩ => ⟨e, h1, h2, h3⟩⟩

/-- `ChunkStopsETB` は `X` が偽の `ChunkStopsETX`（`chunkStopsETB_of_X` の逆）。`X` つきの補題から、`X` のない補題を系として出すのに使う。 -/
theorem chunkStopsETX_of_B {B : Prop} {W T : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hc : ChunkStopsETB B W T run P h n R) : ChunkStopsETX B False W T run P h n R :=
  fun y st J Q hP hst hJe hJT hQT hJ0 hy => by
    obtain ⟨r, s', h1, hc⟩ := hc y st J Q hP hst hJe hJT hQT hJ0 (fun i hi s v hJ hu hR =>
      (hy i hi s v hJ hu hR).imp id (Or.imp id (fun ⟨cl, m, rv, s', h1, _, h3⟩ => ⟨cl, m, rv, s', h1, h3⟩)))
    exact ⟨r, s', h1, hc.imp id fun ⟨e, h1, h2, h3⟩ => ⟨e, h1, h2, h3, False.elim⟩⟩

/-- **受け渡しの段（回しているあいだだけ `T` の番地を書き換え、`break`・例外のあとも戻す形）**: `chunkStopsE_fwdH` の `ChunkStopsETX` 版
（中の呼び出しに前提がない形）。受け渡しの呼び出しは積んだ変数を戻すだけでヒープを変えないので、`T` も `B`・`X` もそのまま外に出る。 -/
theorem chunkStopsETX_fwd {B X : Prop} {W T : Nat → Prop} {inner : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkStopsETX B X W T inner (fun _ => True) h n R) (call : Callee) (c0 : Ctx) :
    ChunkStopsETX B X W T (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R := by
  intro Y st J Q ⟨hm, hx, hls⟩ hst hJe hJT hQT hJ0 hY
  let E0 := st.env
  let J' : Nat → St → Prop := fun i s => ∃ F, s.frames = E0 :: F ∧ J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s => (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧
      ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail })
  obtain ⟨r, s', hrun, hcase⟩ := hin
    (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))
    { st with frames := E0 :: st.frames } J' Q' trivial hst
    (fun i s e ⟨F, hF, hJ⟩ => ⟨F, hF, hJe _ _ e hJ⟩)
    (fun i s H ⟨F, hF, hJ⟩ hu => ⟨F, hF, hJT _ _ H hJ hu⟩)
    (fun e s H hQ hu hl => by
      rcases hQ with ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
      · exact .inl ⟨d, w, rfl, hd, fun E => hQT _ _ H (hQ E) hu hl⟩
      · exact .inr ⟨cl, m, rv, rfl, fun E => hQT _ _ H (hQ E) hu hl⟩)
    ⟨st.frames, rfl, by simpa using hJ0⟩ (by
      intro i hi s v ⟨F, hF, hJs⟩ hext hR
      have hJ1 : J i { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      rcases hY i hi _ v hJ1 hext hR with ⟨v', s2, hY2, he2, ht2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hB, hQ⟩ |
          ⟨cl, m, rv, s2, hY2, hX, hQ⟩
      · left
        refine ⟨v', { s2 with env := s.env, frames := E0 :: s2.frames }, ?_, rfl, ht2, s2.frames, rfl, ?_⟩
        · exact fwdBlk_ok hrs hm hx hls hF hY2 (by simpa using he2)
        · simpa using hJe _ _ s.env hJ2
      · right; left
        exact ⟨d, w, _, fwdBlk_brk hm hF hY2, by simp; omega, hB,
          fun E => .inl ⟨d, w, rfl, hd, fun E' => by simpa using hQ E'⟩⟩
      · right; right
        refine ⟨cl, m, rv, _, fwdBlk_exc hm hF hY2, hX, fun E => .inr ⟨cl, m, rv, rfl, fun E' => ?_⟩⟩
        simpa using hQ E')
  rcases hcase with ⟨v', rfl, he', hh', F, hF, hJn⟩ | ⟨e, rfl, hq, hBr, hXr⟩
  · exact ⟨_, _, callBlockO_ok hrun hF, .inl ⟨_, rfl, rfl, hh', by simpa using hJe _ _ E0 hJn⟩⟩
  rcases hq with ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
  · refine ⟨_, popFrameSt st s', ?_, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ (s'.frames.headD st.env),
      fun hb _ _ _ => hBr hb d w rfl, fun _ _ _ _ h => by cases h⟩⟩
    simp only [callBlockO]
    erw [hrun]
    simp [Nat.ne_of_lt hd]
  · refine ⟨.error (.exc cl m rv), excFix (popFrameSt st) (.exc cl m rv) s', ?_, .inr ⟨_, rfl, ?_, ?_, ?_⟩⟩
    · simp only [callBlockO]
      erw [hrun]
    · simpa [popFrameSt] using hQ (s'.frames.headD st.env)
    · intro _ _ _ h; cases h
    · intro hx' _ _ _ _; exact hXr hx' cl m rv rfl

/-- **受け渡しの段（回しているあいだだけ `T` の番地を書き換え、`break` のあとも戻す形）**: `chunkStopsETX_fwd` の `X` が偽の場合。 -/
theorem chunkStopsETB_fwd {B : Prop} {W T : Nat → Prop} {inner : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkStopsETB B W T inner (fun _ => True) h n R) (call : Callee) (c0 : Ctx) :
    ChunkStopsETB B W T (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R :=
  chunkStopsETB_of_X (chunkStopsETX_fwd hrs (chunkStopsETX_of_B hin) call c0)

/-- **メソッドをはさむ受け渡しの段（回しているあいだだけ `T` の番地を書き換え、`break`・例外のあとも戻す形）**: `chunkStopsE_layer` の
`ChunkStopsETX` 版。 -/
theorem chunkStopsETX_layer {B X : Prop} {W T : Nat → Prop} {run inner : Blk → St → Outcome Value} {P : St → Prop} {h : Heap}
    {n : Nat} {R : Nat → Heap → Value → Prop} {ls : List String} {E0 : Env} (call : Callee) (c0 : Ctx)
    (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkStopsETX B X W T inner (fun _ => True) h n R)
    (hrun : ∀ Y st, P st → HeapUpd W h st.heap →
      run Y st = blockCallEnd st.env (callBlockO (inner (fwdBlk call c0 ls Y)) { st with env := E0 }))
    (hE0 : List.lookup blockMarker E0 = some (.bool true) ∧ List.lookup "%x" E0 = none ∧ ∀ z ∈ ls, List.lookup z E0 = none) :
    ChunkStopsETX B X W T run P h n R := by
  intro Y st J Q hP hst hJe hJT hQT hJ0 hY
  obtain ⟨r, s', hr, hcase⟩ := chunkStopsETX_fwd hrs hin call c0 Y { st with env := E0 } J
    (fun e s => ((∃ d w, e = .brkOut d w) ∨ (∃ cl m rv, e = .exc cl m rv)) ∧ Q e s) hE0 hst hJe hJT
    (fun e s H ⟨he, hQ⟩ hu hl => ⟨he, hQT e s H hQ hu hl⟩) (hJe _ _ _ hJ0)
    (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp id (Or.imp
      (fun ⟨d, w, s', h1, h2, hB, h3⟩ => ⟨d, w, s', h1, h2, hB, fun E => ⟨.inl ⟨d, w, rfl⟩, h3 E⟩⟩)
      (fun ⟨cl, m, rv, s', h1, hX, h3⟩ => ⟨cl, m, rv, s', h1, hX, fun E => ⟨.inr ⟨cl, m, rv, rfl⟩, h3 E⟩⟩)))
  dsimp only at hr
  rw [hrun Y st hP hst, hr]
  rcases hcase with ⟨v', rfl, he', hh', hJn⟩ | ⟨e, rfl, ⟨⟨d, w, rfl⟩ | ⟨cl, m, rv, rfl⟩, hQ⟩, hBr, hXr⟩
  · exact ⟨_, _, rfl, .inl ⟨_, rfl, rfl, hh', hJe _ _ st.env hJn⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ, hBr, hXr⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ, hBr, hXr⟩⟩

/-- **メソッドをはさむ受け渡しの段（回しているあいだだけ `T` の番地を書き換え、`break` のあとも戻す形）**: `chunkStopsETX_layer` の
`X` が偽の場合。 -/
theorem chunkStopsETB_layer {B : Prop} {W T : Nat → Prop} {run inner : Blk → St → Outcome Value} {P : St → Prop} {h : Heap}
    {n : Nat} {R : Nat → Heap → Value → Prop} {ls : List String} {E0 : Env} (call : Callee) (c0 : Ctx)
    (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkStopsETB B W T inner (fun _ => True) h n R)
    (hrun : ∀ Y st, P st → HeapUpd W h st.heap →
      run Y st = blockCallEnd st.env (callBlockO (inner (fwdBlk call c0 ls Y)) { st with env := E0 }))
    (hE0 : List.lookup blockMarker E0 = some (.bool true) ∧ List.lookup "%x" E0 = none ∧ ∀ z ∈ ls, List.lookup z E0 = none) :
    ChunkStopsETB B W T run P h n R :=
  chunkStopsETB_of_X (chunkStopsETX_layer call c0 hrs (chunkStopsETX_of_B hin) hrun hE0)

/-- **受け渡しの段（回しているあいだだけ `T` の番地を書き換える形）**: `chunkStopsETB_fwd` の `B` が偽の場合。 -/
theorem chunkStopsET_fwd {W T : Nat → Prop} {inner : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkStopsET W T inner (fun _ => True) h n R) (call : Callee) (c0 : Ctx) :
    ChunkStopsET W T (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R :=
  chunkStopsET_of_B (chunkStopsETB_fwd hrs (chunkStopsETB_of_ET hin) call c0)

/-- **メソッドをはさむ受け渡しの段（回しているあいだだけ `T` の番地を書き換える形）**: `chunkStopsETB_layer` の `B` が偽の場合。 -/
theorem chunkStopsET_layer {W T : Nat → Prop} {run inner : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} {ls : List String} {E0 : Env} (call : Callee) (c0 : Ctx)
    (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkStopsET W T inner (fun _ => True) h n R)
    (hrun : ∀ Y st, P st → HeapUpd W h st.heap →
      run Y st = blockCallEnd st.env (callBlockO (inner (fwdBlk call c0 ls Y)) { st with env := E0 }))
    (hE0 : List.lookup blockMarker E0 = some (.bool true) ∧ List.lookup "%x" E0 = none ∧ ∀ z ∈ ls, List.lookup z E0 = none) :
    ChunkStopsET W T run P h n R :=
  chunkStopsET_of_B (chunkStopsETB_layer call c0 hrs (chunkStopsETB_of_ET hin) hrun hE0)

/-- **渡す値の関係を弱める**: 渡す値がより強い関係 `R'` を満たすと約束した `ChunkStopsETX` から、それより弱い `R` の約束が従う
（ブロックの側は `R` しか使わないので、`R'` を渡されても困らない）。 -/
theorem chunkStopsETX_mono_R {B X : Prop} {W T : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R R' : Nat → Heap → Value → Prop} (hR : ∀ i H v, R' i H v → R i H v) (hc : ChunkStopsETX B X W T run P h n R') :
    ChunkStopsETX B X W T run P h n R :=
  fun y st J Q hP hst hJe hJT hQT hJ0 hy =>
    hc y st J Q hP hst hJe hJT hQT hJ0 (fun i hi s v hJ hu hr => hy i hi s v hJ hu (hR _ _ _ hr))

end SpinelSem
