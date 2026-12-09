import SpinelSem.ArrFindLemmas

/-!
# 値を順にブロックに渡す呼び出しの約束ごと

docs/decisions/2026-12-04-yield-protocol.md。`chunk`・`chunk_while`・`slice_when` の Enumerator や、配列・Range の `each` の
Enumerator は、どれも「値を順にブロックに渡す呼び出し」で、`map`・`select`・`take_while` などの一般の仕様は、その呼び出しが
どう振る舞うかだけを前提にする。ここには、その前提の形（述語）と、述語どうしの関係と、受け渡しの段（受けた値をそのまま
`yield` するブロックをはさんでも述語が保たれること）を置く。補題のファイルごとに足していったものを、1つに集めた。

## 述語

どれも、ブロックを受けて動く呼び出し `run : Blk → St → Outcome Value` について「ブロックが `i` 番目（`i < n`）に `R i` を満たす値を
受けて、不変条件 `J i` を `J (i + 1)` に進めるなら、呼び出しはこう終わる」と述べる。`h` は呼び出しの前のヒープ、`P` は呼び出す
状態の前提。

| 述語 | ブロックがヒープにしてよいこと | ブロックの `break` | 呼び出しの終わり方 |
| --- | --- | --- | --- |
| `ChunkYields` | 末尾に足す | しない | 正常に終わり `J n` |
| `ChunkYieldsW W` | 末尾に足す・番地 `W` を書き換える | しない | 正常に終わり `J n` |
| `ChunkStopsW W`・`PackStopsW W`（`P` なし） | 同上 | してよい | 正常に終わり `J n`、または `break` のまま止まり `Q` |
| `ChunkErrW W … E` | 同上 | しない | `n` 個を渡したあと失敗 `E` で止まり `J n` |
| `ChunkErrStopsW W … E` | 同上 | してよい | 失敗 `E` で止まり `J n`、または `break` のまま止まり `Q` |
| `PackUntilW W … N` | 同上 | 遅くとも `N` 番目でする | `break` のまま止まり `Q`（自分では終わらない） |

## 述語どうしの関係

矢印の左から右が従う。新しい呼び出しについては、左の端の形（`PackStopsW`・`ChunkErrStopsW`）を示せば、残りは系になる。

    ChunkStopsW（P が常に成り立つ）→ PackStopsW → ChunkYieldsW →（W が空）→ ChunkYields
    ChunkErrStopsW → ChunkErrW
    PackStopsW（長さ n）→ PackUntilW（N < n）

- `packStopsW_of_chunkStopsW`・`chunkYieldsW_of_packStopsW`・`chunkYields_of_W`（逆向きは `chunkYieldsW_of_yields`）・
  `chunkErrW_of_errStopsW`・`packUntilW_of_packStopsW`
- 渡す値の性質 `R` は弱めてよい: `ChunkYieldsW.mono_R`・`PackStopsW.mono_R`・`ChunkErrW.mono_R`・`ChunkErrStopsW.mono_R`

## 受け渡しの段

`chunk` の Enumerator の `each` は、Enumerator → 組の配列の `%chunk_y` → 配列の `%chunk_p` と、受けた値をそのまま `yield` する
ブロック `|%x| yield %x` をはさんで呼び出しを重ねる。重ねても述語は保たれる:
`chunkYields_fwd`・`chunkYieldsW_fwd`・`chunkStopsW_fwd`・`chunkErrW_fwd`・`chunkErrStopsW_fwd`。
-/

namespace SpinelSem


/-! ## ヒープの書き換え（`HeapUpd`）

`map`・`select` などの本体は、`each` に渡すブロックの中で、呼び出しの前に作った結果の配列に `<<` で足す。これはヒープの末尾に
足すのではなく、決まった番地のオブジェクトを書き換える。書き換えてよい番地の集まり `W` を引数にして、「末尾に伸ばし、`W` の
番地だけを書き換えた」ことを `HeapUpd W H H'` と書く。 -/

/-- **ヒープの書き換え**: `H'` は `H` を末尾に伸ばし、`W` の番地だけを書き換えたもの（`W` の外の番地のオブジェクトは同じ）。 -/
def HeapUpd (W : Nat → Prop) (H H' : Heap) : Prop :=
  H.length ≤ H'.length ∧ ∀ i, i < H.length → ¬ W i → H'[i]? = H[i]?

theorem HeapUpd.refl (W : Nat → Prop) (H : Heap) : HeapUpd W H H := ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

theorem HeapUpd.trans {W : Nat → Prop} {H1 H2 H3 : Heap} (a : HeapUpd W H1 H2) (b : HeapUpd W H2 H3) : HeapUpd W H1 H3 :=
  ⟨Nat.le_trans a.1 b.1, fun i hi hw => by rw [b.2 i (Nat.lt_of_lt_of_le hi a.1) hw, a.2 i hi hw]⟩

theorem HeapUpd.append (W : Nat → Prop) (H t : Heap) : HeapUpd W H (H ++ t) :=
  ⟨by simp, fun i hi _ => List.getElem?_append_left hi⟩

theorem HeapUpd.set {W : Nat → Prop} {H : Heap} {q : Nat} (hq : W q) (o : HeapObj) : HeapUpd W H (H.set q o) := by
  refine ⟨by simp, fun i _ hw => ?_⟩
  have : q ≠ i := fun h => hw (h ▸ hq)
  simp [this]

theorem HeapUpd.arrGet {W : Nat → Prop} {H H' : Heap} {b : Nat} {ys : List Value} (hu : HeapUpd W H H') (hb : ¬ W b)
    (ha : arrGet H b = some ys) : arrGet H' b = some ys := by
  have hl := arrGet_lt ha
  unfold SpinelSem.arrGet at ha ⊢; rw [hu.2 b hl hb]; exact ha

theorem HeapUpd.fieldsGet {W : Nat → Prop} {H H' : Heap} {b : Nat} {fs : List (String × Value)} (hu : HeapUpd W H H')
    (hb : ¬ W b) (ha : fieldsGet H b = some fs) : fieldsGet H' b = some fs := by
  have hl := fieldsGet_lt ha
  unfold SpinelSem.fieldsGet at ha ⊢; rw [hu.2 b hl hb]; exact ha

theorem HeapUpd.getElem? {W : Nat → Prop} {H H' : Heap} {b : Nat} {o : HeapObj} (hu : HeapUpd W H H') (hb : ¬ W b)
    (ha : H[b]? = some o) : H'[b]? = some o := by
  have hl : b < H.length := by
    rcases Nat.lt_or_ge b H.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at ha; cases ha
  rw [hu.2 b hl hb]; exact ha

/-- 書き換えてよい番地がなければ、ヒープは末尾に伸びるだけ。 -/
theorem heapUpd_false_iff {H H' : Heap} : HeapUpd (fun _ => False) H H' ↔ ∃ t, H' = H ++ t := by
  constructor
  · intro ⟨hl, he⟩
    have htake : H'.take H.length = H := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_take]
      by_cases hi : i < H.length
      · simp only [hi, ite_true]; exact he i hi id
      · simp only [hi, ite_false]; rw [List.getElem?_eq_none (by omega)]
    refine ⟨H'.drop H.length, ?_⟩
    calc H' = H'.take H.length ++ H'.drop H.length := (List.take_append_drop _ _).symm
      _ = H ++ H'.drop H.length := by rw [htake]
  · rintro ⟨t, rfl⟩; exact HeapUpd.append _ _ _

theorem HeapUpd.mono {W W' : Nat → Prop} {H H' : Heap} (hW : ∀ i, W i → W' i) (hu : HeapUpd W H H') : HeapUpd W' H H' :=
  ⟨hu.1, fun i hi hw => hu.2 i hi (fun h => hw (hW i h))⟩

/-- 末尾に空の配列を足して、その番地だけを書き換えたヒープは、元のヒープの番地を変えていない。 -/
theorem heapUpd_alloc_mono {h H : Heap} (hu : HeapUpd (· = h.length) (h ++ [HeapObj.arr []]) H) :
    HeapUpd (fun j => h.length ≤ j) h H :=
  HeapUpd.mono (fun j (hj : j = h.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hu)

/-- 結果の2つの配列の番地（`partition` が書き換えてよい番地）。 -/
def PartW (h : Heap) : Nat → Prop := fun j => j = h.length ∨ j = h.length + 1

/-- `partition` の本体は結果の配列を2つ先に作る。その2つだけを書き換えたヒープは、元のヒープの番地を変えていない
（`heapUpd_alloc_mono` の、配列が2つの版）。 -/
theorem heapUpd_part_mono {h H : Heap} (hu : HeapUpd (PartW h) (h ++ [.arr [], .arr []]) H) :
    HeapUpd (fun j => h.length ≤ j) h H :=
  HeapUpd.mono (fun j (hj : PartW h j) => by rcases hj with hj | hj <;> omega) ((HeapUpd.append _ _ _).trans hu)

theorem set_append_ext {H0 t : Heap} {q : Nat} (hq : H0.length ≤ q) (o : HeapObj) :
    ∃ t', (H0 ++ t).set q o = H0 ++ t' := ⟨t.set (q - H0.length) o, by rw [List.set_append_right _ _ hq]⟩

/-! ## 述語 -/

/-- **区切りを順にブロックに渡す呼び出しの仕様**: `run y st` はブロック `y` を受けて動く呼び出し。前提 `P st` のもとで、
`i < n` についてそのときのヒープで `R i` を満たす値を順にブロックに渡す。ブロックはヒープの末尾に足してよく、不変条件 `J i` を
`J (i + 1)` に進めるなら、呼び出しは正常に終わり、ローカル変数を変えず、ヒープは末尾に足すだけで、`J n` が成り立つ。 -/
def ChunkYields (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat) (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop), P st → (∃ t, st.heap = h ++ t) →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → (∃ t, s.heap = h ++ t) → R i s.heap v →
      ∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') →
    ∃ r s', run y st = (.ok r, s') ∧ s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J n s'

/-- **区切りを順にブロックに渡す呼び出しの仕様（書き換えてよい番地つき）**: `ChunkYields` の、ブロックがヒープの `W` の番地を
書き換えてよい形。呼び出し全体もヒープを末尾に伸ばし、`W` の番地だけを書き換える。 -/
def ChunkYieldsW (W : Nat → Prop) (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat)
    (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop), P st → HeapUpd W h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R i s.heap v →
      ∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') →
    ∃ r s', run y st = (.ok r, s') ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s'

/-- **書き換えてよい番地つきで、途中で止まりうる `%each_pack`**: `ChunkYieldsW` に、ブロックが `break` で抜ける場合（
`PackSeqR` の形）を足したもの。ブロックが番地 `W` だけを書き換えて（とヒープの末尾に足して）`J i` を `J (i + 1)` に進めるなら
正常に終わり、`break` で抜けるならその失敗で終わる。 -/
def PackStopsW (W : Nat → Prop) (run : Blk → St → Outcome Value) (h : Heap) (n : Nat) (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), HeapUpd W h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R i s.heap v →
      (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E })) →
    ∃ r s', run y st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s') ∨ (∃ e, r = .error e ∧ Q e s'))

/-- `PackStopsW` に、呼び出す状態の前提 `P` を足したもの。 -/
def ChunkStopsW (W : Nat → Prop) (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat)
    (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), P st → HeapUpd W h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R i s.heap v →
      (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E })) →
    ∃ r s', run y st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s') ∨ (∃ e, r = .error e ∧ Q e s'))

/-- **区切りを渡したあと決まった失敗で止まる形**（`ChunkYieldsW` の失敗版）: ブロック `y` が `i` 番目（`i < n`）の値を受けて
成功し続けるなら、`run y st` は `n` 個を渡したあと失敗 `E` で止まる。止まったときの状態は、ローカル変数と呼び出し元の
変数の積み（`env`・`frames`）を除いて `J n` を満たす（例外で抜けると、途中の呼び出しが `frames` を戻すため）。 -/
def ChunkErrW (W : Nat → Prop) (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat)
    (R : Nat → Heap → Value → Prop) (E : Error) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop), P st → HeapUpd W h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R i s.heap v →
      ∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') →
    ∃ s', run y st = (.error E, s') ∧ HeapUpd W h s'.heap ∧ ∃ (e : Env) (F : List Env), J n { s' with env := e, frames := F }

/-- **途中で `break` してもよく、最後は例外で止まる形**: `ChunkErrW` の、ブロックが `break` で外へ抜けてよい形（`ChunkStopsW` と同じ
`Q`）。ブロックが `n` 個の値をどれも受け取って値を返せば例外 `E` で止まり（`J n`）、途中で `break` すればそのまま `Q` で止まる。 -/
def ChunkErrStopsW (W : Nat → Prop) (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat)
    (R : Nat → Heap → Value → Prop) (E : Error) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), P st → HeapUpd W h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R i s.heap v →
      (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E })) →
    ∃ r s', run y st = (r, s') ∧
      ((r = .error E ∧ HeapUpd W h s'.heap ∧ ∃ (e : Env) (F : List Env), J n { s' with env := e, frames := F }) ∨
        (∃ e, r = .error e ∧ Q e s'))

/-- **ブロックが `break` か例外で抜けてよい形**: `ChunkStopsW` の、ブロックが例外で抜けてもよい形。ブロックが例外で
抜けたら、呼び出しも同じ例外で止まる。例外で抜けたときの状態の前提 `Q` は、ローカル変数（`env`）によらないものとして渡す
（例外で抜けると、途中の呼び出しがローカル変数を戻すため）。`frames` は途中の呼び出しが積んだ分を戻すので、ブロックが抜けたときの
ままになる。`ChunkStopsW` はその系（`chunkStopsW_of_chunkStopsE`）。 -/
def ChunkStopsE (W : Nat → Prop) (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat)
    (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), P st → HeapUpd W h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R i s.heap v →
      (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) →
    ∃ r s', run y st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s') ∨ (∃ e, r = .error e ∧ Q e s'))

/-! ## 述語どうしの関係 -/

/-- 書き換えてよい番地がない `ChunkYieldsW` は `ChunkYields`。 -/
theorem chunkYields_of_W {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hw : ChunkYieldsW (fun _ => False) run P h n R) : ChunkYields run P h n R := by
  intro y st J hP hst hJe hJh hJ0 hy
  obtain ⟨r, s', hr, he, hu, hJ⟩ := hw y st J hP (heapUpd_false_iff.2 hst) hJe hJh hJ0 (by
    intro i hi s v hJ hs hR
    obtain ⟨v', s', h1, h2, ⟨t, ht⟩, h4⟩ := hy i hi s v hJ (heapUpd_false_iff.1 hs) hR
    exact ⟨v', s', h1, h2, heapUpd_false_iff.2 ⟨t, ht⟩, h4⟩)
  exact ⟨r, s', hr, he, heapUpd_false_iff.1 hu, hJ⟩

/-- 逆向き: `ChunkYields` は、書き換えてよい番地がない `ChunkYieldsW`。 -/
theorem chunkYieldsW_of_yields {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hw : ChunkYields run P h n R) : ChunkYieldsW (fun _ => False) run P h n R := by
  intro y st J hP hst hJe hJh hJ0 hy
  obtain ⟨r, s', hr, he, hu, hJ⟩ := hw y st J hP (heapUpd_false_iff.1 hst) hJe hJh hJ0 (by
    intro i hi s v hJ hs hR
    obtain ⟨v', s', h1, h2, hu, h4⟩ := hy i hi s v hJ (heapUpd_false_iff.2 hs) hR
    exact ⟨v', s', h1, h2, heapUpd_false_iff.1 hu, h4⟩)
  exact ⟨r, s', hr, he, heapUpd_false_iff.2 hu, hJ⟩

/-- 止まらないブロックについては、`PackStopsW` から `ChunkYieldsW` が従う。 -/
theorem chunkYieldsW_of_packStopsW {W : Nat → Prop} {run : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hp : PackStopsW W run h n R) : ChunkYieldsW W run (fun _ => True) h n R := by
  intro y st J _ hst hJe hJh hJ0 hy
  obtain ⟨r, s', hr, hc⟩ := hp y st J (fun _ _ => False) hst hJe hJh hJ0
    (fun i hi s v hJ hs hR => .inl (hy i hi s v hJ hs hR))
  rcases hc with ⟨v', rfl, he, hu, hJ⟩ | ⟨e, -, hf⟩
  · exact ⟨v', s', hr, he, hu, hJ⟩
  · exact hf.elim

theorem packStopsW_of_chunkStopsW {W : Nat → Prop} {run : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hc : ChunkStopsW W run (fun _ => True) h n R) : PackStopsW W run h n R :=
  fun y st J Q => hc y st J Q trivial

/-- 例外で抜けてよい形 `ChunkStopsE` から、`break` だけで抜ける形 `ChunkStopsW` が従う。 -/
theorem chunkStopsW_of_chunkStopsE {W : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hc : ChunkStopsE W run P h n R) : ChunkStopsW W run P h n R := by
  intro y st J Q hP hst hJe hJh hJ0 hy
  exact hc y st J Q hP hst hJe hJh hJ0 (fun i hi s v hJ hu hR => (hy i hi s v hJ hu hR).imp id .inl)

/-- 呼ぶときの状態の前提がない `ChunkStopsE` から `PackStopsW` が従う。 -/
theorem packStopsW_of_chunkStopsE {W : Nat → Prop} {run : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hc : ChunkStopsE W run (fun _ => True) h n R) : PackStopsW W run h n R :=
  fun y st J Q hst hJe hJh hJ0 hy => chunkStopsW_of_chunkStopsE hc y st J Q trivial hst hJe hJh hJ0 hy

/-- 止まらないブロックについては、`ChunkErrStopsW` から `ChunkErrW` が従う。 -/
theorem chunkErrW_of_errStopsW {W : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} {E : Error} (hp : ChunkErrStopsW W run P h n R E) : ChunkErrW W run P h n R E := by
  intro y st J hP hst hJe hJh hJ0 hy
  obtain ⟨r, s', hr, hc⟩ := hp y st J (fun _ _ => False) hP hst hJe hJh hJ0
    (fun i hi s v hJ hs hR => .inl (hy i hi s v hJ hs hR))
  rcases hc with ⟨rfl, hu, hJ⟩ | ⟨e, -, hf⟩
  · exact ⟨s', hr, hu, hJ⟩
  · exact hf.elim

/-- 渡す値についての性質 `R'` が `R` より強ければ、`R'` の `ChunkErrStopsW` から `R` の `ChunkErrStopsW` が従う。 -/
theorem ChunkErrStopsW.mono_R {W : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R R' : Nat → Heap → Value → Prop} {E : Error} (hRR : ∀ i H v, R' i H v → R i H v)
    (hw : ChunkErrStopsW W run P h n R' E) : ChunkErrStopsW W run P h n R E := by
  intro y st J Q hP hst hJe hJh hJ0 hy
  exact hw y st J Q hP hst hJe hJh hJ0 (fun i hi s v hJ hs hR => hy i hi s v hJ hs (hRR i s.heap v hR))

/-- 渡す値についての性質 `R'` が `R` より強ければ、`R'` の `ChunkYieldsW` から `R` の `ChunkYieldsW` が従う。 -/
theorem ChunkYieldsW.mono_R {W : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R R' : Nat → Heap → Value → Prop} (hRR : ∀ i H v, R' i H v → R i H v) (hw : ChunkYieldsW W run P h n R') :
    ChunkYieldsW W run P h n R := by
  intro y st J hP hst hJe hJh hJ0 hy
  exact hw y st J hP hst hJe hJh hJ0 (fun i hi s v hJ hs hR => hy i hi s v hJ hs (hRR i s.heap v hR))

/-- 渡す値についての性質 `R'` が `R` より強ければ、`R'` の `PackStopsW` から `R` の `PackStopsW` が従う。 -/
theorem PackStopsW.mono_R {W : Nat → Prop} {run : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R R' : Nat → Heap → Value → Prop} (hRR : ∀ i H v, R' i H v → R i H v) (hw : PackStopsW W run h n R') :
    PackStopsW W run h n R := by
  intro y st J Q hst hJe hJh hJ0 hy
  exact hw y st J Q hst hJe hJh hJ0 (fun i hi s v hJ hs hR => hy i hi s v hJ hs (hRR i s.heap v hR))

/-- 渡す値についての性質 `R'` が `R` より強ければ、`R'` の `ChunkErrW` から `R` の `ChunkErrW` が従う。 -/
theorem ChunkErrW.mono_R {W : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R R' : Nat → Heap → Value → Prop} {E : Error} (hRR : ∀ i H v, R' i H v → R i H v) (hw : ChunkErrW W run P h n R' E) :
    ChunkErrW W run P h n R E := by
  intro y st J hP hst hJe hJh hJ0 hy
  exact hw y st J hP hst hJe hJh hJ0 (fun i hi s v hJ hs hR => hy i hi s v hJ hs (hRR i s.heap v hR))

/-! ## 受け渡しの段 -/

theorem restore_x_set {E : Env} (hx : List.lookup "%x" E = none) (v : Value) : restoreVars E ["%x"] (E.set "%x" v) = E :=
  restore_set_of_none hx

theorem restore_xy_set {E : Env} (hx : List.lookup "%x" E = none) (hy : List.lookup "%y" E = none) (v : Value) :
    restoreVars E ["%x", "%y"] (E.set "%x" v) = E := by
  have h1 : restoreVars E ["%x"] (E.set "%x" v) = E := restore_set_of_none hx
  simp only [restoreVars, hx, hy] at h1 ⊢
  rw [h1]; exact filter_ne_of_lookup_none hy

theorem restoreVars_lookup_notin (saved : Env) {ls : List String} {x : String} (h : x ∉ ls) (env : Env) :
    List.lookup x (restoreVars saved ls env) = List.lookup x env := by
  induction ls generalizing env with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [restoreVars]
    rw [ih h.2]
    cases List.lookup y saved with
    | some v => exact lookup_set_ne _ _ h.1
    | none => exact lookup_filter_ne _ h.1

theorem restoreVars_lookup_none (saved : Env) {ls : List String} {x : String} (hs : List.lookup x saved = none) :
    ∀ env, (List.lookup x env = none ∨ x ∈ ls) → List.lookup x (restoreVars saved ls env) = none := by
  induction ls with
  | nil => intro env h; simp only [List.not_mem_nil, or_false] at h; exact h
  | cons y ys ih =>
    intro env h
    simp only [restoreVars]
    apply ih
    by_cases hxy : x = y
    · subst hxy; left; simp only [hs]; exact lookup_filter_self _ _
    · rcases h with h | h
      · left
        cases List.lookup y saved with
        | some v => rw [lookup_set_ne _ _ hxy]; exact h
        | none => rw [lookup_filter_ne _ hxy]; exact h
      · simp only [List.mem_cons, hxy, false_or] at h; right; exact h

/-- 受け渡しのブロック `|%x| yield %x` の1回ぶん（外のブロックが値を返す場合）: 変数の積みの先頭が `E0` の状態 `s` で値 `v` を受けると、
`%x` に `v` を入れた環境で外のブロック `Y` を呼ぶ。`Y` が環境を変えずに値 `v'` を返せば、受け渡しのブロックも `v'` を返し、
積みの先頭は `E0` に戻る（`hrs`: 後始末で `%x` と `ls` が消える）。4つの受け渡しの段 `*_fwd` が使う。 -/
theorem fwdBlk_ok {call : Callee} {c0 : Ctx} {ls : List String} {Y : Blk} {E0 : Env} {F : List Env} {s s2 : St} {v v' : Value}
    (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hm : List.lookup blockMarker E0 = some (.bool true)) (hx : List.lookup "%x" E0 = none)
    (hls : ∀ z ∈ ls, List.lookup z E0 = none) (hF : s.frames = E0 :: F)
    (hY2 : Y [v] { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } = (.ok v', s2))
    (he2 : s2.env = E0.set "%x" v) :
    yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }) [v] s =
      (.ok v', { s2 with env := s.env, frames := E0 :: s2.frames }) := by
  have hm1 : List.lookup blockMarker (E0.set "%x" v) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide)]; exact hm
  rw [yieldBlkO_cons hF]
  simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, Env.lookup_set_self,
    yieldM, yieldO, hm1, hY2]
  rw [he2, hrs _ _ hx hls]

/-- 受け渡しのブロックの1回ぶん（外のブロックが `break` する場合）: 外のブロックの `break` はそのまま外へ抜ける（例外と同じに、
受け渡しのブロックはローカル変数と、積んだ変数を戻す）。 -/
theorem fwdBlk_brk {call : Callee} {c0 : Ctx} {ls : List String} {Y : Blk} {E0 : Env} {F : List Env} {s s2 : St} {v w : Value}
    {d : Nat} (hm : List.lookup blockMarker E0 = some (.bool true)) (hF : s.frames = E0 :: F)
    (hY2 : Y [v] { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } = (.error (.brkOut d w), s2)) :
    yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }) [v] s =
      (.error (.brkOut d w), { s2 with env := s.env, frames := restoreVars E0 ls s2.env :: s2.frames }) := by
  have hm1 : List.lookup blockMarker (E0.set "%x" v) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide)]; exact hm
  rw [yieldBlkO_cons hF]
  simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, Env.lookup_set_self,
    yieldM, yieldO, hm1, hY2]

/-- 受け渡しのブロックの1回ぶん（外のブロックが例外で抜ける場合）: 外のブロックの例外はそのまま外へ抜ける（受け渡しのブロックは
ローカル変数と、積んだ変数を戻す）。 -/
theorem fwdBlk_exc {call : Callee} {c0 : Ctx} {ls : List String} {Y : Blk} {E0 : Env} {F : List Env} {s s2 : St} {v : Value}
    {cl m : String} {rv : Value} (hm : List.lookup blockMarker E0 = some (.bool true)) (hF : s.frames = E0 :: F)
    (hY2 : Y [v] { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } = (.error (.exc cl m rv), s2)) :
    yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }) [v] s =
      (.error (.exc cl m rv), { s2 with env := s.env, frames := restoreVars E0 ls s2.env :: s2.frames }) := by
  have hm1 : List.lookup blockMarker (E0.set "%x" v) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide)]; exact hm
  rw [yieldBlkO_cons hF]
  simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, Env.lookup_set_self,
    yieldM, yieldO, hm1, hY2]

/-- **受け渡しの段（書き換えてよい番地つき）**: `chunkYields_fwd` の `ChunkYieldsW` 版。 -/
theorem chunkYieldsW_fwd {W : Nat → Prop} {inner : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkYieldsW W inner (fun _ => True) h n R) (call : Callee) (c0 : Ctx) :
    ChunkYieldsW W (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R := by
  intro Y st J ⟨hm, hx, hls⟩ hst hJe hJh hJ0 hY
  let E0 := st.env
  let J' : Nat → St → Prop := fun i s => ∃ F, s.frames = E0 :: F ∧ J i { s with frames := F }
  obtain ⟨r, s', hrun, he', hh', F, hF, hJn⟩ := hin
    (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))
    { st with frames := E0 :: st.frames } J' trivial hst
    (fun i s e ⟨F, hF, hJ⟩ => ⟨F, hF, hJe _ _ e hJ⟩)
    (fun i s t ⟨F, hF, hJ⟩ => ⟨F, hF, hJh _ _ t hJ⟩)
    ⟨st.frames, rfl, by simpa using hJ0⟩ (by
      intro i hi s v ⟨F, hF, hJs⟩ hext hR
      have hJ1 : J i { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      obtain ⟨v', s2, hY2, he2, ht2, hJ2⟩ := hY i hi _ v hJ1 hext hR
      refine ⟨v', { s2 with env := s.env, frames := E0 :: s2.frames }, ?_, rfl, ht2, s2.frames, rfl, ?_⟩
      · exact fwdBlk_ok hrs hm hx hls hF hY2 (by simpa using he2)
      · simpa using hJe _ _ s.env hJ2)
  refine ⟨r, { s' with env := E0, frames := F }, callBlockO_ok hrun hF, rfl, hh', ?_⟩
  simpa using hJe _ _ E0 hJn

/-- **受け渡しの段**: 受けた値をそのまま `yield` するブロック `|%x| yield %x` をつけて呼び出しを重ねても、`ChunkYields` は保たれる
（ブロックを渡した呼び出し `callBlockO` は呼び出し元の変数を積み、ブロックはそれを読んで外のブロックを呼ぶ）。 -/
theorem chunkYields_fwd {inner : Blk → St → Outcome Value} {h : Heap} {n : Nat} {R : Nat → Heap → Value → Prop}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkYields inner (fun _ => True) h n R) (call : Callee) (c0 : Ctx) :
    ChunkYields (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R :=
  chunkYields_of_W (chunkYieldsW_fwd hrs (chunkYieldsW_of_yields hin) call c0)

/-- **受け渡しの段（途中で止まりうる形）**: `chunkYieldsW_fwd` の `PackStopsW` 版。外のブロックの `break` の行き先は、受け渡しの
呼び出しより外（`frames` の長さが呼び出しの時点より小さい）なので、受け渡しの呼び出し（`callBlockO`）は止まったまま素通りする。 -/
theorem chunkStopsW_fwd {W : Nat → Prop} {inner : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : PackStopsW W inner h n R) (call : Callee) (c0 : Ctx) :
    ChunkStopsW W (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R := by
  intro Y st J Q ⟨hm, hx, hls⟩ hst hJe hJh hJ0 hY
  let E0 := st.env
  let J' : Nat → St → Prop := fun i s => ∃ F, s.frames = E0 :: F ∧ J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧
    ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }
  obtain ⟨r, s', hrun, hcase⟩ := hin
    (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))
    { st with frames := E0 :: st.frames } J' Q' hst
    (fun i s e ⟨F, hF, hJ⟩ => ⟨F, hF, hJe _ _ e hJ⟩)
    (fun i s t ⟨F, hF, hJ⟩ => ⟨F, hF, hJh _ _ t hJ⟩)
    ⟨st.frames, rfl, by simpa using hJ0⟩ (by
      intro i hi s v ⟨F, hF, hJs⟩ hext hR
      have hJ1 : J i { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      rcases hY i hi _ v hJ1 hext hR with ⟨v', s2, hY2, he2, ht2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hQ⟩
      · left
        refine ⟨v', { s2 with env := s.env, frames := E0 :: s2.frames }, ?_, rfl, ht2, s2.frames, rfl, ?_⟩
        · exact fwdBlk_ok hrs hm hx hls hF hY2 (by simpa using he2)
        · simpa using hJe _ _ s.env hJ2
      · right
        exact ⟨d, w, _, fwdBlk_brk hm hF hY2, by simp; omega, fun E => ⟨d, w, rfl, hd, fun E' => by simpa using hQ E'⟩⟩)
  rcases hcase with ⟨v', rfl, he', hh', F, hF, hJn⟩ | ⟨e, rfl, d, w, rfl, hd, hQ⟩
  · exact ⟨_, _, callBlockO_ok hrun hF, .inl ⟨_, rfl, rfl, hh', by simpa using hJe _ _ E0 hJn⟩⟩
  · refine ⟨_, popFrameSt st s', ?_, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ (s'.frames.headD st.env)⟩⟩
    simp only [callBlockO]
    erw [hrun]
    simp [Nat.ne_of_lt hd]

/-- **受け渡しの段（例外で抜けてよい形・ヒープについての前提を渡す形）**: `chunkStopsW_fwd` の `ChunkStopsE` 版で、中の呼び出しが
呼び出しの時点のヒープについての前提 `Ph` をとる形。外のブロックが例外で抜ければ、受け渡しのブロックと中の呼び出しを素通りし、
受け渡しの呼び出し（`callBlockO`）が積んだ変数を戻して同じ例外で止まる。受け渡しの呼び出しはヒープを変えずに中を呼ぶので、
前提 `Ph` はそのまま渡る。 -/
theorem chunkStopsE_fwdH {W : Nat → Prop} {inner : Blk → St → Outcome Value} {Ph : Heap → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkStopsE W inner (fun s => Ph s.heap) h n R) (call : Callee) (c0 : Ctx) :
    ChunkStopsE W (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => Ph s.heap ∧ List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R := by
  intro Y st J Q ⟨hPh, hm, hx, hls⟩ hst hJe hJh hJ0 hY
  let E0 := st.env
  let J' : Nat → St → Prop := fun i s => ∃ F, s.frames = E0 :: F ∧ J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s => (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧
      ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail })
  obtain ⟨r, s', hrun, hcase⟩ := hin
    (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))
    { st with frames := E0 :: st.frames } J' Q' hPh hst
    (fun i s e ⟨F, hF, hJ⟩ => ⟨F, hF, hJe _ _ e hJ⟩)
    (fun i s t ⟨F, hF, hJ⟩ => ⟨F, hF, hJh _ _ t hJ⟩)
    ⟨st.frames, rfl, by simpa using hJ0⟩ (by
      intro i hi s v ⟨F, hF, hJs⟩ hext hR
      have hJ1 : J i { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      rcases hY i hi _ v hJ1 hext hR with ⟨v', s2, hY2, he2, ht2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hQ⟩ |
          ⟨cl, m, rv, s2, hY2, hQ⟩
      · left
        refine ⟨v', { s2 with env := s.env, frames := E0 :: s2.frames }, ?_, rfl, ht2, s2.frames, rfl, ?_⟩
        · exact fwdBlk_ok hrs hm hx hls hF hY2 (by simpa using he2)
        · simpa using hJe _ _ s.env hJ2
      · right; left
        exact ⟨d, w, _, fwdBlk_brk hm hF hY2, by simp; omega, fun E => .inl ⟨d, w, rfl, hd, fun E' => by simpa using hQ E'⟩⟩
      · right; right
        refine ⟨cl, m, rv, _, fwdBlk_exc hm hF hY2, fun E => .inr ⟨cl, m, rv, rfl, fun E' => ?_⟩⟩
        simpa using hQ E')
  rcases hcase with ⟨v', rfl, he', hh', F, hF, hJn⟩ | ⟨e, rfl, ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩⟩
  · exact ⟨_, _, callBlockO_ok hrun hF, .inl ⟨_, rfl, rfl, hh', by simpa using hJe _ _ E0 hJn⟩⟩
  · refine ⟨_, popFrameSt st s', ?_, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ (s'.frames.headD st.env)⟩⟩
    simp only [callBlockO]
    erw [hrun]
    simp [Nat.ne_of_lt hd]
  · refine ⟨.error (.exc cl m rv), excFix (popFrameSt st) (.exc cl m rv) s', ?_, .inr ⟨_, rfl, ?_⟩⟩
    · simp only [callBlockO]
      erw [hrun]
    · simpa [popFrameSt] using hQ (s'.frames.headD st.env)

/-- **受け渡しの段（例外で抜けてよい形）**: `chunkStopsE_fwdH` の、中の呼び出しに前提がない形。 -/
theorem chunkStopsE_fwd {W : Nat → Prop} {inner : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkStopsE W inner (fun _ => True) h n R) (call : Callee) (c0 : Ctx) :
    ChunkStopsE W (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R :=
  fun Y st J Q hP => chunkStopsE_fwdH (Ph := fun _ => True) hrs hin call c0 Y st J Q ⟨trivial, hP⟩

/-- 捕まえる呼び出しの深さと違う `brkOut` は、`callBlockO` を通り抜ける（積んだ呼び出し元の変数は戻す）。 -/
theorem callBlockO_brkOut_ne {inv : St → Outcome Value} {st s : St} {d : Nat} {v : Value}
    (h : inv { st with frames := st.env :: st.frames } = (.error (.brkOut d v), s)) (hd : d ≠ st.frames.length) :
    callBlockO inv st = (.error (.brkOut d v), popFrameSt st s) := by
  simp [callBlockO, h, hd]

/-- ブロックを渡した呼び出しが例外で止まれば、積んだ変数を戻して（`excFix`）同じ例外で止まる。 -/
theorem callBlockO_exc {inv : St → Outcome Value} {st s : St} {cl m : String} {rv : Value}
    (h : inv { st with frames := st.env :: st.frames } = (.error (.exc cl m rv), s)) :
    callBlockO inv st = (.error (.exc cl m rv), excFix (popFrameSt st) (.exc cl m rv) s) := by
  simp [callBlockO, h]

/-- **受け渡しの段（失敗で止まる形）**: `chunkYieldsW_fwd` の `ChunkErrW` 版。中が例外で止まれば、受け渡しの呼び出し
（`callBlockO`）は積んだ変数を戻して（`excFix`）同じ例外で止まる。 -/
theorem chunkErrW_fwd {W : Nat → Prop} {inner : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} {cl m : String} {rv : Value}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkErrW W inner (fun _ => True) h n R (.exc cl m rv)) (call : Callee) (c0 : Ctx) :
    ChunkErrW W (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R (.exc cl m rv) := by
  intro Y st J ⟨hm, hx, hls⟩ hst hJe hJh hJ0 hY
  let E0 := st.env
  let J' : Nat → St → Prop := fun i s => ∃ F, s.frames = E0 :: F ∧ J i { s with frames := F }
  obtain ⟨s', hrun, hh', e, F', F, hF, hJn⟩ := hin
    (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))
    { st with frames := E0 :: st.frames } J' trivial hst
    (fun i s e ⟨F, hF, hJ⟩ => ⟨F, hF, hJe _ _ e hJ⟩)
    (fun i s t ⟨F, hF, hJ⟩ => ⟨F, hF, hJh _ _ t hJ⟩)
    ⟨st.frames, rfl, by simpa using hJ0⟩ (by
      intro i hi s v ⟨F, hF, hJs⟩ hext hR
      have hJ1 : J i { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      obtain ⟨v', s2, hY2, he2, ht2, hJ2⟩ := hY i hi _ v hJ1 hext hR
      refine ⟨v', { s2 with env := s.env, frames := E0 :: s2.frames }, ?_, rfl, ht2, s2.frames, rfl, ?_⟩
      · exact fwdBlk_ok hrs hm hx hls hF hY2 (by simpa using he2)
      · simpa using hJe _ _ s.env hJ2)
  refine ⟨excFix (popFrameSt st) (.exc cl m rv) s', ?_, hh', e, F, ?_⟩
  · simp only [callBlockO]
    erw [hrun]
  · simpa [popFrameSt] using hJn

/-- **受け渡しの段**: `chunkErrW_fwd` と `chunkStopsW_fwd` を合わせた形。中が例外で止まれば同じ例外で止まり、外のブロックが
`break` すれば、その行き先は受け渡しの呼び出しより外なので素通りする。 -/
theorem chunkErrStopsW_fwd {W : Nat → Prop} {inner : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} {cl m : String} {rv : Value}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkErrStopsW W inner (fun _ => True) h n R (.exc cl m rv)) (call : Callee) (c0 : Ctx) :
    ChunkErrStopsW W (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R (.exc cl m rv) := by
  intro Y st J Q ⟨hm, hx, hls⟩ hst hJe hJh hJ0 hY
  let E0 := st.env
  let J' : Nat → St → Prop := fun i s => ∃ F, s.frames = E0 :: F ∧ J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧
    ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }
  obtain ⟨r, s', hrun, hcase⟩ := hin
    (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))
    { st with frames := E0 :: st.frames } J' Q' trivial hst
    (fun i s e ⟨F, hF, hJ⟩ => ⟨F, hF, hJe _ _ e hJ⟩)
    (fun i s t ⟨F, hF, hJ⟩ => ⟨F, hF, hJh _ _ t hJ⟩)
    ⟨st.frames, rfl, by simpa using hJ0⟩ (by
      intro i hi s v ⟨F, hF, hJs⟩ hext hR
      have hJ1 : J i { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      rcases hY i hi _ v hJ1 hext hR with ⟨v', s2, hY2, he2, ht2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hQ⟩
      · left
        refine ⟨v', { s2 with env := s.env, frames := E0 :: s2.frames }, ?_, rfl, ht2, s2.frames, rfl, ?_⟩
        · exact fwdBlk_ok hrs hm hx hls hF hY2 (by simpa using he2)
        · simpa using hJe _ _ s.env hJ2
      · right
        exact ⟨d, w, _, fwdBlk_brk hm hF hY2, by simp; omega, fun E => ⟨d, w, rfl, hd, fun E' => by simpa using hQ E'⟩⟩)
  rcases hcase with ⟨rfl, hh', e, F, ⟨F', hF, hJn⟩⟩ | ⟨e, rfl, d, w, rfl, hd, hQ⟩
  · refine ⟨_, excFix (popFrameSt st) (.exc cl m rv) s', ?_, .inl ⟨rfl, hh', e, F', ?_⟩⟩
    · simp only [callBlockO]
      erw [hrun]
    · simpa [popFrameSt] using hJn
  · refine ⟨_, popFrameSt st s', ?_, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ (s'.frames.headD st.env)⟩⟩
    simp only [callBlockO]
    erw [hrun]
    simp [Nat.ne_of_lt hd]

/-! ## メソッドをはさむ受け渡しの段

`chunk` の Enumerator の `each` → 組の配列の `%chunk_y` → 配列の `%chunk_p` のような受け渡しでは、上の段は「受けた値をそのまま
`yield` するブロック（`fwdBlk`）をつけて下の段を呼ぶ」だけの組み込みのメソッドになっている。そういうメソッドの呼び出しは、評価器を
開くと、下の段の呼び出しに `blockCallEnd` をかぶせた形になる（段ごとの `*_unfold` の等式）。この形の呼び出しについては、下の段の
述語から上の段の述語が従う（`packStopsW_layer`・`chunkErrStopsW_layer`）。段ごとの定理は、評価器を開く等式を1つ示せば、あとは
この2つの補題から出る。 -/

/-- 受けた値をそのまま外のブロック `Y` に `yield` するブロック `|%x| yield %x`（`ls` はこのブロックのローカル変数の名前）。 -/
abbrev fwdBlk (call : Callee) (c : Ctx) (ls : List String) (Y : Blk) : Blk :=
  yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c with blk := some Y })

/-- ブロックを渡した組み込みのメソッドの呼び出しの終わり方（`invokeBlockO` の後半）: 本体の結果 `x` について、`return` の値は
呼び出しの値にし、値を返して終わるならローカル変数を呼び出し元のもの `E` に戻す。失敗で終わるなら状態はそのまま。 -/
def blockCallEnd (E : Env) (x : Outcome Value) : Outcome Value :=
  match catchRetO x with
  | (.ok v, s) => (.ok v, { s with env := E })
  | (.error e, s) => (.error e, s)

/-- **メソッドをはさむ受け渡しの段（途中で止まりうる形）**: 呼び出し `run` が、メソッドのローカル変数 `E0` で始めて、受けた値を
そのまま `yield` するブロックをつけて `inner` を呼ぶだけのメソッドなら（`hrun`）、`inner` の `PackStopsW` から `run` の `ChunkStopsW` が
従う。`hrun` は呼ぶときの状態の前提 `P` のもとで示せばよい（たとえば Enumerator が覚えた受け手を `P` から読むので、ブロックが
Enumerator の番地を書き換えてよい）。`hrs` と `hE0` は、受け渡しのブロックの変数 `%x`・`ls` がメソッドのローカル変数と重ならないこと。 -/
theorem chunkStopsW_layer {W : Nat → Prop} {run inner : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} {ls : List String} {E0 : Env} (call : Callee) (c0 : Ctx)
    (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : PackStopsW W inner h n R)
    (hrun : ∀ Y st, P st → HeapUpd W h st.heap →
      run Y st = blockCallEnd st.env (callBlockO (inner (fwdBlk call c0 ls Y)) { st with env := E0 }))
    (hE0 : List.lookup blockMarker E0 = some (.bool true) ∧ List.lookup "%x" E0 = none ∧ ∀ z ∈ ls, List.lookup z E0 = none) :
    ChunkStopsW W run P h n R := by
  intro Y st J Q hP hst hJe hJh hJ0 hY
  obtain ⟨r, s', hr, hcase⟩ := chunkStopsW_fwd hrs hin call c0 Y { st with env := E0 } J
    (fun e s => (∃ d w, e = .brkOut d w) ∧ Q e s) hE0 hst hJe hJh (hJe _ _ _ hJ0)
    (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp id
      (fun ⟨d, w, s', h1, h2, h3⟩ => ⟨d, w, s', h1, h2, fun E => ⟨⟨d, w, rfl⟩, h3 E⟩⟩))
  dsimp only at hr
  rw [hrun Y st hP hst, hr]
  rcases hcase with ⟨v', rfl, he', hh', hJn⟩ | ⟨e, rfl, ⟨d, w, rfl⟩, hQ⟩
  · exact ⟨_, _, rfl, .inl ⟨_, rfl, rfl, hh', hJe _ _ st.env hJn⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩

/-- **メソッドをはさむ受け渡しの段（例外で抜けてよい形・ヒープについての前提を渡す形）**: `chunkStopsW_layer` の `ChunkStopsE` 版で、
呼ぶときの前提 `P` のうちヒープについての前提 `Ph` を中の呼び出しへ渡す形。 -/
theorem chunkStopsE_layerH {W : Nat → Prop} {run inner : Blk → St → Outcome Value} {P : St → Prop} {Ph : Heap → Prop} {h : Heap}
    {n : Nat} {R : Nat → Heap → Value → Prop} {ls : List String} {E0 : Env} (call : Callee) (c0 : Ctx)
    (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkStopsE W inner (fun s => Ph s.heap) h n R) (hPh : ∀ st, P st → Ph st.heap)
    (hrun : ∀ Y st, P st → HeapUpd W h st.heap →
      run Y st = blockCallEnd st.env (callBlockO (inner (fwdBlk call c0 ls Y)) { st with env := E0 }))
    (hE0 : List.lookup blockMarker E0 = some (.bool true) ∧ List.lookup "%x" E0 = none ∧ ∀ z ∈ ls, List.lookup z E0 = none) :
    ChunkStopsE W run P h n R := by
  intro Y st J Q hP hst hJe hJh hJ0 hY
  obtain ⟨r, s', hr, hcase⟩ := chunkStopsE_fwdH hrs hin call c0 Y { st with env := E0 } J
    (fun e s => ((∃ d w, e = .brkOut d w) ∨ (∃ cl m rv, e = .exc cl m rv)) ∧ Q e s) ⟨hPh st hP, hE0⟩ hst hJe hJh
    (hJe _ _ _ hJ0)
    (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp id (Or.imp
      (fun ⟨d, w, s', h1, h2, h3⟩ => ⟨d, w, s', h1, h2, fun E => ⟨.inl ⟨d, w, rfl⟩, h3 E⟩⟩)
      (fun ⟨cl, m, rv, s', h1, h3⟩ => ⟨cl, m, rv, s', h1, fun E => ⟨.inr ⟨cl, m, rv, rfl⟩, h3 E⟩⟩)))
  dsimp only at hr
  rw [hrun Y st hP hst, hr]
  rcases hcase with ⟨v', rfl, he', hh', hJn⟩ | ⟨e, rfl, ⟨d, w, rfl⟩ | ⟨cl, m, rv, rfl⟩, hQ⟩
  · exact ⟨_, _, rfl, .inl ⟨_, rfl, rfl, hh', hJe _ _ st.env hJn⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩

/-- **メソッドをはさむ受け渡しの段（例外で抜けてよい形）**: `chunkStopsE_layerH` の、中の呼び出しに前提がない形。 -/
theorem chunkStopsE_layer {W : Nat → Prop} {run inner : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} {ls : List String} {E0 : Env} (call : Callee) (c0 : Ctx)
    (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkStopsE W inner (fun _ => True) h n R)
    (hrun : ∀ Y st, P st → HeapUpd W h st.heap →
      run Y st = blockCallEnd st.env (callBlockO (inner (fwdBlk call c0 ls Y)) { st with env := E0 }))
    (hE0 : List.lookup blockMarker E0 = some (.bool true) ∧ List.lookup "%x" E0 = none ∧ ∀ z ∈ ls, List.lookup z E0 = none) :
    ChunkStopsE W run P h n R :=
  chunkStopsE_layerH (Ph := fun _ => True) call c0 hrs hin (fun _ _ => trivial) hrun hE0

/-- **メソッドをはさむ受け渡しの段（`P` なしの形）**: `chunkStopsW_layer` の `P` が常に成り立つ場合。 -/
theorem packStopsW_layer {W : Nat → Prop} {run inner : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} {ls : List String} {E0 : Env} (call : Callee) (c0 : Ctx)
    (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : PackStopsW W inner h n R)
    (hrun : ∀ Y st, HeapUpd W h st.heap →
      run Y st = blockCallEnd st.env (callBlockO (inner (fwdBlk call c0 ls Y)) { st with env := E0 }))
    (hE0 : List.lookup blockMarker E0 = some (.bool true) ∧ List.lookup "%x" E0 = none ∧ ∀ z ∈ ls, List.lookup z E0 = none) :
    PackStopsW W run h n R :=
  packStopsW_of_chunkStopsW (chunkStopsW_layer (P := fun _ => True) call c0 hrs hin (fun Y st _ => hrun Y st) hE0)

/-- **メソッドをはさむ受け渡しの段（例外で止まり、途中で `break` してもよい形）**: `packStopsW_layer` の `ChunkErrStopsW` 版。 -/
theorem chunkErrStopsW_layer {W : Nat → Prop} {run inner : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} {cl m : String} {rv : Value} {ls : List String} {E0 : Env} (call : Callee) (c0 : Ctx)
    (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkErrStopsW W inner (fun _ => True) h n R (.exc cl m rv))
    (hrun : ∀ Y st, HeapUpd W h st.heap →
      run Y st = blockCallEnd st.env (callBlockO (inner (fwdBlk call c0 ls Y)) { st with env := E0 }))
    (hE0 : List.lookup blockMarker E0 = some (.bool true) ∧ List.lookup "%x" E0 = none ∧ ∀ z ∈ ls, List.lookup z E0 = none) :
    ChunkErrStopsW W run (fun _ => True) h n R (.exc cl m rv) := by
  intro Y st J Q _ hst hJe hJh hJ0 hY
  obtain ⟨r, s', hr, hcase⟩ := chunkErrStopsW_fwd hrs hin call c0 Y { st with env := E0 } J
    (fun e s => (∃ d w, e = .brkOut d w) ∧ Q e s) hE0 hst hJe hJh (hJe _ _ _ hJ0)
    (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp id
      (fun ⟨d, w, s', h1, h2, h3⟩ => ⟨d, w, s', h1, h2, fun E => ⟨⟨d, w, rfl⟩, h3 E⟩⟩))
  dsimp only at hr
  rw [hrun Y st hst, hr]
  rcases hcase with ⟨rfl, hh', e, F, hJn⟩ | ⟨e, rfl, ⟨d, w, rfl⟩, hQ⟩
  · exact ⟨_, _, rfl, .inl ⟨rfl, hh', e, F, hJn⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩

/-! ## 自分では終わらない呼び出し -/

/-- **自分では終わらない、`break` で止まる形**: `i ≤ N` 番目にそのときのヒープで `R i` を満たす値を順にブロックに渡す呼び出し。
ブロックが `i < N` 番目までは不変条件 `J i` を `J (i + 1)` に進め、どこか（遅くとも `N` 番目）で `break` で抜けるなら、呼び出しは
その `break` で止まる。`PackStopsW` と違い、正常に終わる場合がない（終わりのない列の `%each_pack` のように、ブロックが止めない
かぎり値を渡し続ける）。ヒープの扱いは `PackStopsW` と同じ。終わりのある列も、長さが `N` より大きければこの形を満たす
（`packUntilW_of_packStopsW`）。 -/
def PackUntilW (W : Nat → Prop) (run : Blk → St → Outcome Value) (h : Heap) (N : Nat) (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), HeapUpd W h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i, i ≤ N → ∀ s v, J i s → HeapUpd W h s.heap → R i s.heap v →
      (i < N ∧ ∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E })) →
    ∃ e s', run y st = (.error e, s') ∧ Q e s'

/-- 値を `n` 個渡して終わる呼び出し（`PackStopsW`）は、`N < n` なら `N` 番目までに止まる形を満たす（`N` 番目で `break` するので、
最後まで渡しきることはない）。 -/
theorem packUntilW_of_packStopsW {W : Nat → Prop} {run : Blk → St → Outcome Value} {h : Heap} {n N : Nat}
    {R : Nat → Heap → Value → Prop} (hp : PackStopsW W run h n R) (hN : N < n) : PackUntilW W run h N R := by
  intro y st J Q hst hJe hJh hJ0 hy
  obtain ⟨r, s', hr, hcase⟩ := hp y st (fun i s => i ≤ N ∧ J i s) Q hst
    (fun i s e ⟨hi, hJ⟩ => ⟨hi, hJe _ _ e hJ⟩) (fun i s t ⟨hi, hJ⟩ => ⟨hi, hJh _ _ t hJ⟩) ⟨Nat.zero_le _, hJ0⟩
    (fun i _ s v ⟨hiN, hJ⟩ hu hR => (hy i hiN s v hJ hu hR).imp
      (fun ⟨hlt, v', s', h1, h2, h3, h4⟩ => ⟨v', s', h1, h2, h3, hlt, h4⟩) id)
  rcases hcase with ⟨v', -, -, -, hle, -⟩ | ⟨e, rfl, hQ⟩
  · omega
  · exact ⟨e, s', hr, hQ⟩

/-- **メソッドをはさむ受け渡しの段（自分では終わらない形）**: `packStopsW_layer` の `PackUntilW` 版。受けた値をそのまま `yield` する
ブロックをつけて `inner` を呼ぶだけのメソッド `run` は、`inner` の `PackUntilW` を受け継ぐ。 -/
theorem packUntilW_layer {W : Nat → Prop} {run inner : Blk → St → Outcome Value} {h : Heap} {N : Nat}
    {R : Nat → Heap → Value → Prop} {ls : List String} {E0 : Env} (call : Callee) (c0 : Ctx)
    (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : PackUntilW W inner h N R)
    (hrun : ∀ Y st, HeapUpd W h st.heap →
      run Y st = blockCallEnd st.env (callBlockO (inner (fwdBlk call c0 ls Y)) { st with env := E0 }))
    (hE0 : List.lookup blockMarker E0 = some (.bool true) ∧ List.lookup "%x" E0 = none ∧ ∀ z ∈ ls, List.lookup z E0 = none) :
    PackUntilW W run h N R := by
  intro Y st J Q hst hJe hJh hJ0 hY
  obtain ⟨hm, hx, hls⟩ := hE0
  let J' : Nat → St → Prop := fun i s => ∃ F, s.frames = E0 :: F ∧ J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧
    ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }
  obtain ⟨e, s', hrun', d, w, rfl, hd, hQ⟩ := hin (fwdBlk call c0 ls Y)
    { st with env := E0, frames := E0 :: st.frames } J' Q' hst
    (fun i s e ⟨F, hF, hJ⟩ => ⟨F, hF, hJe _ _ e hJ⟩)
    (fun i s t ⟨F, hF, hJ⟩ => ⟨F, hF, hJh _ _ t hJ⟩)
    ⟨st.frames, rfl, by simpa using hJe _ _ E0 hJ0⟩ (by
      intro i hi s v ⟨F, hF, hJs⟩ hext hR
      have hJ1 : J i { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      rcases hY i hi _ v hJ1 hext hR with ⟨hlt, v', s2, hY2, he2, ht2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hQ⟩
      · left
        refine ⟨hlt, v', { s2 with env := s.env, frames := E0 :: s2.frames }, ?_, rfl, ht2, s2.frames, rfl, ?_⟩
        · exact fwdBlk_ok hrs hm hx hls hF hY2 (by simpa using he2)
        · simpa using hJe _ _ s.env hJ2
      · right
        exact ⟨d, w, _, fwdBlk_brk hm hF hY2, by simp; omega, fun E => ⟨d, w, rfl, hd, fun E' => by simpa using hQ E'⟩⟩)
  have hcb : callBlockO (inner (fwdBlk call c0 ls Y)) { st with env := E0 } =
      (.error (.brkOut d w), popFrameSt { st with env := E0 } s') := by
    simp only [callBlockO]
    erw [hrun']
    simp [Nat.ne_of_lt hd]
  refine ⟨_, popFrameSt { st with env := E0 } s', ?_, by simpa [popFrameSt] using hQ (s'.frames.headD E0)⟩
  rw [hrun Y st hst, hcb]
  rfl

/-- 値の関係を弱めても `ChunkStopsE` は保たれる。 -/
theorem chunkStopsE_weakenR {W : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R R' : Nat → Heap → Value → Prop} (hRR : ∀ i H v, R i H v → R' i H v) (hc : ChunkStopsE W run P h n R) :
    ChunkStopsE W run P h n R' :=
  fun y st J Q hP hst hJe hJh hJ0 hy => hc y st J Q hP hst hJe hJh hJ0 (fun i hi s v hJ hu hR => hy i hi s v hJ hu (hRR i _ v hR))

end SpinelSem
