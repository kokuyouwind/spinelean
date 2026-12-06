import SpinelSem.EnumPrimLemmas

/-!
# 段階55: ヒープが伸びる Enumerator（`with_index`）の `next`・`peek`

docs/decisions/2026-12-03-enumerator-with-index.md。段階53 の `PackSeq` は「`%each_pack` がブロックに渡す値の列はヒープによらず、
ブロックの前後でヒープが変わらない」ことを前提にしていた。`e.with_index(off)` の Enumerator の `%each_pack` は、値と添字の組を
毎回新しい配列 `[x, i]` にして渡すので、値を1つ渡すたびにヒープの末尾が伸び、渡す値（配列の番地）もそのときのヒープで決まる。
さらに、元の Enumerator の `%each_pack` に渡すブロック（`with_index` の本体）自身がヒープの末尾に組の配列を足す。

そこで、値の列 `ys` の代わりに「`i` 番目に渡す値 `v` がヒープ `H` で満たす性質」`R i H v` と長さ `n` を使い、ヒープは
**末尾に足すだけ**（前の番地は変えない）とした一般の形 `PackSeqR` を置く。

- `PackSeqR ms c h a d n R`: `%each_pack` は `i < n` について、その時点のヒープで `R i` を満たす値を順にブロックに渡す。
  ブロックはヒープの末尾に足してよく、不変条件 `J i` を `J (i + 1)` に進めるなら正常に終わり（ヒープは末尾に足すだけ）、
  `break` で（`%each_pack` を呼んだところより外へ）抜けるならその失敗で終わる。`d` は呼び出しの深さの余裕
- `NextOkNilD ms h a d`: `%next_ok` が nil を返す（深さの余裕 `d`。`d = 0` なら段階53 の `NextOkNil`）
- `enum_next_r`・`enum_next_end_r`・`enum_peek_r`・`enum_peek_end_r`: `PackSeqR` を前提にした `next`・`peek` の一般の仕様。
  返す値は、回し直したあとのヒープ `st.heap ++ t` で `R i` を満たす
- 配列・Range・Integer（`times`・`upto`・`downto`）・String（`each_char`）の Enumerator の `PackSeqR`（`seqR ys`。段階52〜54 の
  `%each_pack` の補題を、ブロックがヒープを伸ばしてよい形で示し直したもの）
- `wi_packSeqR`・`wi_nextOkNil`・`wi_enum_src`: `with_index(off)` で重ねた Enumerator は、元の Enumerator が満たせば満たす
  （値は `wiR`: 新しい配列 `[x, off + i]`）。`with_index_enumr`: ブロックなしの `e.with_index(off)` が Enumerator を作る
-/

namespace SpinelSem


/-- **ヒープが伸びてよい形の値の列**: ヒープが `h` のとき、番地 `a` の Enumerator の `%each_pack`（ブロックつき）は、`i < n` について
その時点のヒープ `H` で `R i H v` を満たす値 `v` を順にブロックに渡す。ブロックはヒープを変えないものとし、ブロックを呼ぶあいだに
`%each_pack` はヒープの末尾に足してよい（不変条件 `J` はヒープの末尾に足しても保たれるものとする）。 -/
def PackSeqR (ms : Methods) (c : Ctx) (h : Heap) (a d : Nat) (n : Nat) (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (k : Nat) (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), st.heap = h →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → (∃ t, s.heap = h ++ t) → R i s.heap v →
      (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ Q (.brkOut d w) s')) →
    ∃ r s', table ms (k + d + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J n s') ∨ (∃ e, r = .error e ∧ Q e s'))

/-- ヒープが `h` のとき、番地 `a` の Enumerator の `%next_ok` は nil を返し、状態を変えない（呼び出しの深さに `d` の余裕が要る形）。
`d = 0` なら段階53 の `NextOkNil` と同じ。 -/
def NextOkNilD (ms : Methods) (h : Heap) (a d : Nat) : Prop :=
  ∀ k c (st : St), st.heap = h → table ms (k + d + 1) "Enumerator#%next_ok" [.ref "Enumerator" a] c st = (.ok .nil, st)

theorem nextOkNilD_of {ms : Methods} {h : Heap} {a : Nat} (hok : NextOkNil ms h a) : NextOkNilD ms h a 0 := by
  intro k c st hh; simpa using hok k c st hh

/-- **`N` 番目までに止まる形**（段階85）: `PackSeqR` の、ブロックが遅くとも `N` 番目で `break` する場合だけを述べる形。
ヒープが `h` のとき、番地 `a` の Enumerator の `%each_pack` は、`i ≤ N` について `R i` を満たす値を順にブロックに渡し、
ブロックの `break` で止まる。終わりのない列の Enumerator（自分では終わらない `%each_pack`）も満たす。`next`・`peek` は
`i` 番目で `break` するブロックで `%each_pack` を回し直すので、この形があれば足りる（`enum_next_u`・`enum_peek_u`）。 -/
def PackSeqU (ms : Methods) (c : Ctx) (h : Heap) (a d : Nat) (N : Nat) (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (k : Nat) (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), st.heap = h →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i, i ≤ N → ∀ s v, J i s → (∃ t, s.heap = h ++ t) → R i s.heap v →
      (i < N ∧ ∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ Q (.brkOut d w) s')) →
    ∃ e s', table ms (k + d + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } st =
      (.error e, s') ∧ Q e s'

/-- 値を `n` 個渡す `PackSeqR` は、`N < n` なら `N` 番目までに止まる形を満たす。 -/
theorem packSeqU_of_packSeqR {ms : Methods} {c : Ctx} {h : Heap} {a d n N : Nat} {R : Nat → Heap → Value → Prop}
    (hp : PackSeqR ms c h a d n R) (hN : N < n) : PackSeqU ms c h a d N R := by
  intro k y st J Q hst hJe hJh hJ0 hy
  obtain ⟨r, s', hr, hcase⟩ := hp k y st (fun i s => i ≤ N ∧ J i s) Q hst
    (fun i s e ⟨hi, hJ⟩ => ⟨hi, hJe _ _ e hJ⟩) (fun i s t ⟨hi, hJ⟩ => ⟨hi, hJh _ _ t hJ⟩) ⟨Nat.zero_le _, hJ0⟩
    (fun i _ s v ⟨hiN, hJ⟩ hu hR => (hy i hiN s v hJ hu hR).imp
      (fun ⟨hlt, v', s', h1, h2, h3, h4⟩ => ⟨v', s', h1, h2, h3, hlt, h4⟩) id)
  rcases hcase with ⟨v', -, -, -, hle, -⟩ | ⟨e, rfl, hQ⟩
  · omega
  · exact ⟨e, s', hr, hQ⟩

/-- `next` の中心（ヒープが伸びてよい形）: `%each_pack` を回し直し、`i` 番目の値で止まる（`%each_pack` は `i` 番目までに止まる形 `PackSeqU` であればよい）。止まったときのヒープ `st.heap ++ t` で
その値は `R i` を満たす。 -/
theorem enum_scan_u {ms : Methods} {k a d i : Nat} {R : Nat → Heap → Value → Prop} {c : Ctx} {st : St}
    (hpack : PackSeqU ms c st.heap a d i R) (hfits : ∀ m : Nat, m ≤ i → Fits c.mode (m : Int)) :
    ∃ E v t, sendBlock (table ms (k + d + 2)) (.ref "Enumerator" a) "%each_pack" []
        (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + d + 2)) enumrScanBody)) c
        { env := [(enumR, .nil), (enumF, .bool false), (enumI, .int 0), (enumrK, .int i), (selfKey, .ref "Enumerator" a)],
          out := st.out, heap := st.heap, frames := st.frames } =
        (.ok .nil, { env := E, out := st.out, heap := st.heap ++ t, frames := st.frames }) ∧
      List.lookup enumF E = some (.bool true) ∧ List.lookup enumR E = some v ∧ R i (st.heap ++ t) v ∧
      List.lookup selfKey E = some (.ref "Enumerator" a) ∧ List.lookup ctorKey E = none := by
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  generalize hY : yieldBlkO _ _ _ = Y
  let E0 : Env := [(enumR, .nil), (enumF, .bool false), (enumI, .int 0), (enumrK, .int i), (selfKey, .ref "Enumerator" a)]
  let S1 : St := { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames }
  let J : Nat → St → Prop := fun j s => j ≤ i ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
    List.lookup enumI E = some (.int j) ∧ List.lookup enumrK E = some (.int i) ∧ List.lookup enumF E = some (.bool false) ∧
    List.lookup selfKey E = some (.ref "Enumerator" a) ∧ List.lookup ctorKey E = none ∧
    List.lookup enumX E = none ∧ List.lookup enumY E = none ∧ List.lookup cmpVar E = none
  let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ (∃ t, s.heap = st.heap ++ t) ∧ s.out = st.out ∧
    ∃ E v, s.frames = E :: st.frames ∧ List.lookup enumF E = some (.bool true) ∧ List.lookup enumR E = some v ∧
      R i s.heap v ∧ List.lookup selfKey E = some (.ref "Enumerator" a) ∧ List.lookup ctorKey E = none
  obtain ⟨e, s', hcall, he, ⟨t, hsh⟩, hso, E, v, hsf, hF, hR, hRv, hS, hC⟩ := hpack k Y S1 J Q rfl
    (fun j s e h => h) (fun j s t h => h) ⟨Nat.zero_le _, rfl, E0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by
    intro j hj s v ⟨hji, hso, E, hsf, hI, hK, hF, hS, hC, hX, hYv, hCv⟩ hext hR
    subst hY
    rw [yieldBlkO_cons hsf]
    simp only [enumI, enumX, enumrK, enumF, enumY, cmpVar, selfKey, ctorKey] at hI hK hF hS hC hX hYv hCv
    by_cases hji' : j = i
    · subst hji'
      right
      simp [blockM, yieldArgs_one, bindParams, enumrScanBody, denote, rubym, lookup_set_ite, env_lookup_eq, hI, hK,
        enumI, enumX, enumrK, enumF, enumR, enumY, cmpVar, evalBinOp_eq, binop, binopO, breakM, RubyM.throw]
      refine ⟨_, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, by simp [S1], rfl, hext, hso, _, v, rfl, ?_, ?_, hR, ?_, ?_⟩ <;>
        simp only [restoreVars, hX, hYv, hCv, enumF, enumR, selfKey, ctorKey] <;>
        simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hS, hC]
    · left
      refine ⟨by omega, ?_⟩
      have hfj : Fits c.mode ((j : Int) + 1) := by have := hfits (j + 1) (by omega); simpa using this
      simp [blockM, yieldArgs_one, bindParams, enumrScanBody, denote, rubym, lookup_set_ite, env_lookup_eq, hI, hK,
        enumI, enumX, enumrK, enumF, enumR, enumY, cmpVar, evalBinOp_eq, binop, binopO,  
        evalBinOp_add hfj]
      have hne : ¬ ((j : Int) = i) := by omega
      simp only [hne, ite_false, retToO, handleO, excO]
      refine ⟨_, _, rfl, rfl, ⟨[], by simp⟩, by omega, hso, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [restoreVars, hX, hYv, hCv, enumF, enumI, enumrK, enumX, enumY, cmpVar, selfKey, ctorKey] <;>
        simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hS, hC, hK, hF]
      done)
  subst he
  refine ⟨E, v, t, ?_, hF, hR, hsh ▸ hRv, hS, hC⟩
  have hcall' : table ms (k + d + 2) (blockName (methodKey "Enumerator" "%each_pack")) [.ref "Enumerator" a]
      { c with blk := some Y } S1 = (.error (.brkOut st.frames.length .nil), s') := hcall
  simp only [callBlockO]
  rw [hcall']
  simp [popFrameO, hsf, hsh, hso]

/-- `next` の中心（値を `n` 個渡す形 `PackSeqR`）: `enum_scan_u` の系。 -/
theorem enum_scan_r {ms : Methods} {k a d i n : Nat} {R : Nat → Heap → Value → Prop} {c : Ctx} {st : St}
    (hpack : PackSeqR ms c st.heap a d n R) (hi : i < n) (hfits : ∀ m : Nat, m ≤ n → Fits c.mode (m : Int)) :
    ∃ E v t, sendBlock (table ms (k + d + 2)) (.ref "Enumerator" a) "%each_pack" []
        (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + d + 2)) enumrScanBody)) c
        { env := [(enumR, .nil), (enumF, .bool false), (enumI, .int 0), (enumrK, .int i), (selfKey, .ref "Enumerator" a)],
          out := st.out, heap := st.heap, frames := st.frames } =
        (.ok .nil, { env := E, out := st.out, heap := st.heap ++ t, frames := st.frames }) ∧
      List.lookup enumF E = some (.bool true) ∧ List.lookup enumR E = some v ∧ R i (st.heap ++ t) v ∧
      List.lookup selfKey E = some (.ref "Enumerator" a) ∧ List.lookup ctorKey E = none :=
  enum_scan_u (packSeqU_of_packSeqR hpack hi) (fun m hm => hfits m (by omega))

/-- `next` の中心（最後まで回った形、ヒープが伸びてよい形）: 位置 `i` が長さ以上なら、`%each_pack` は止まらずに回りきる。 -/
theorem enum_scan_end_r {ms : Methods} {k a d i n : Nat} {R : Nat → Heap → Value → Prop} {c : Ctx} {st : St}
    (hpack : PackSeqR ms c st.heap a d n R) (hi : n ≤ i) (hfits : ∀ m : Nat, m ≤ n → Fits c.mode (m : Int)) :
    ∃ E v t, sendBlock (table ms (k + d + 2)) (.ref "Enumerator" a) "%each_pack" []
        (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + d + 2)) enumrScanBody)) c
        { env := [(enumR, .nil), (enumF, .bool false), (enumI, .int 0), (enumrK, .int i), (selfKey, .ref "Enumerator" a)],
          out := st.out, heap := st.heap, frames := st.frames } =
        (.ok v, { env := E, out := st.out, heap := st.heap ++ t, frames := st.frames }) ∧
      List.lookup enumF E = some (.bool false) ∧
      List.lookup selfKey E = some (.ref "Enumerator" a) ∧ List.lookup ctorKey E = none := by
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  generalize hY : yieldBlkO _ _ _ = Y
  let E0 : Env := [(enumR, .nil), (enumF, .bool false), (enumI, .int 0), (enumrK, .int i), (selfKey, .ref "Enumerator" a)]
  let S1 : St := { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames }
  let J : Nat → St → Prop := fun j s => j ≤ n ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
    List.lookup enumI E = some (.int j) ∧ List.lookup enumrK E = some (.int i) ∧ List.lookup enumF E = some (.bool false) ∧
    List.lookup selfKey E = some (.ref "Enumerator" a) ∧ List.lookup ctorKey E = none ∧
    List.lookup enumX E = none ∧ List.lookup enumY E = none ∧ List.lookup cmpVar E = none
  let Q : Error → St → Prop := fun _ _ => False
  obtain ⟨r, s', hcall, hcase⟩ := hpack k Y S1 J Q rfl
    (fun j s e h => h) (fun j s t h => h) ⟨Nat.zero_le _, rfl, E0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by
    intro j hj s v ⟨hji, hso, E, hsf, hI, hK, hF, hS, hC, hX, hYv, hCv⟩ _ _
    subst hY
    rw [yieldBlkO_cons hsf]
    simp only [enumI, enumX, enumrK, enumF, enumY, cmpVar, selfKey, ctorKey] at hI hK hF hS hC hX hYv hCv
    have hfj : Fits c.mode ((j : Int) + 1) := by have := hfits (j + 1) (by omega); simpa using this
    have hji' : ¬ j = i := by omega
    left
    simp [blockM, yieldArgs_one, bindParams, enumrScanBody, denote, rubym, lookup_set_ite, env_lookup_eq, hI, hK,
      enumI, enumX, enumrK, enumF, enumR, enumY, cmpVar, evalBinOp_eq, binop, binopO,  
      evalBinOp_add hfj]
    have hne : ¬ ((j : Int) = i) := by omega
    simp only [hne, ite_false, retToO, handleO, excO]
    refine ⟨_, _, rfl, rfl, ⟨[], by simp⟩, by omega, hso, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [restoreVars, hX, hYv, hCv, enumF, enumI, enumrK, enumX, enumY, cmpVar, selfKey, ctorKey] <;>
      simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hS, hC, hK, hF]
    done)
  rcases hcase with ⟨v', rfl, hse, ⟨t, hsh⟩, hJn⟩ | ⟨e, rfl, he⟩
  · obtain ⟨-, hso, E, hsf, -, -, hF, hS, hC, -⟩ := hJn
    refine ⟨E, v', t, ?_, hF, hS, hC⟩
    have hcall' : table ms (k + d + 2) (blockName (methodKey "Enumerator" "%each_pack")) [.ref "Enumerator" a]
        { c with blk := some Y } S1 = (.ok v', s') := hcall
    simp only [callBlockO]
    rw [hcall']
    simp [popFrameO, hsf, hsh, hso]
  · exact he.elim

theorem fieldsGet_append_list {h : Heap} {a : Nat} {fs : List (String × Value)} (hf : fieldsGet h a = some fs) (t : Heap) :
    fieldsGet (h ++ t) a = some fs := by
  have ha := fieldsGet_lt hf
  simp only [fieldsGet, List.getElem?_append_left ha] at hf ⊢; exact hf

theorem arrGet_append_list {h : Heap} {a : Nat} {ys : List Value} (hg : arrGet h a = some ys) (t : Heap) :
    arrGet (h ++ t) a = some ys := by
  have ha := arrGet_lt hg
  simp only [arrGet, List.getElem?_append_left ha] at hg ⊢; exact hg

theorem EnumSt.append {h : Heap} {a i : Nat} {r m g : Value} {pk : Option Value} (hE : EnumSt h a r m g i pk) (t : Heap) :
    EnumSt (h ++ t) a r m g i pk := by
  obtain ⟨fs, hf, rest⟩ := hE; exact ⟨fs, fieldsGet_append_list hf t, rest⟩

theorem EnumObj.append {h : Heap} {a : Nat} {r m g : Value} (hE : EnumObj h a r m g) (t : Heap) :
    EnumObj (h ++ t) a r m g := by
  obtain ⟨fs, hf, rest⟩ := hE; exact ⟨fs, fieldsGet_append_list hf t, rest⟩

/-- **`next` の一般の仕様（ヒープが伸びてよい形、段階85 で `PackSeqU` に一般化）**: 覚えた値がなく、`%each_pack` が `i` 番目までに止まる形なら、`next` は、回し直したあとの
ヒープ `st.heap ++ t` で `R i` を満たす値 `v` を返し、位置を `i + 1` に進める。ヒープは、末尾に `t` を足したうえで
Enumerator の番地 `a` だけを書き換える。 -/
theorem enum_next_u {ms : Methods} {k a d i : Nat} {r m g : Value} {R : Nat → Heap → Value → Prop} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hE : EnumSt st.heap a r m g i none) (hpack : PackSeqU ms c st.heap a d i R) (hok : NextOkNilD ms st.heap a d)
    (hm : c.mode = .cruby ∨ i + 1 < 9223372036854775807) :
    ∃ v t st', table ms (k + d + 3) "Enumerator#next" [.ref "Enumerator" a] c st = (.ok v, st') ∧ R i (st.heap ++ t) v ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧ EnumSt st'.heap a r m g (i + 1) none ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ q, q ≠ a → st'.heap[q]? = (st.heap ++ t)[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, harg, hpos, hdone, hpeek⟩ := hE
  simp only at hpeek
  have hfits : ∀ m : Nat, m ≤ i + 1 → Fits c.mode (m : Int) := fun m hm' =>
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#next" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_next, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hok := hok (k + 1) c { env := [(selfKey, Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } rfl
  simp only [selfKey, show k + 1 + d + 1 = k + d + 2 by omega] at hok
  obtain ⟨E, v, t, hscan, hF, hR, hRv, hS, hC⟩ := enum_scan_u (k := k) (st := st) hpack (fun m hm => hfits m (by omega))
  simp [enumrScanBody, denote, rubym, enumX, enumY, enumI, enumF, enumR, enumrK, cmpVar, selfKey] at hscan hF hR hS
  simp only [ctorKey] at hC
  have hEf : E.lookup "%f" = .bool true := by simp [env_lookup_eq, hF]
  have hEr : E.lookup "%r" = v := by simp [env_lookup_eq, hR]
  have hf' := fieldsGet_append_list hf t
  have hal := fieldsGet_lt hf'
  refine ⟨v, t, ?_⟩
  rcases hpos with hp | ⟨rfl, hp⟩
  · simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, show (Value.int (i : Int)).truthy = true from rfl,
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, lookup_filter2, env_lookup_filter1, ivarSet, ivarSetO, curRef, ctorKey, selfKey, hC, hS, hf', hEf, List.lookup, enumV, St.setHeap, fieldsGet_set_self hal]
    have hfi : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
    have hp' : Env.lookup fs "@%pos" = .int i := hp
    simp [lookup_filter2, env_lookup_set_ite, enumrHasPeek, enumrPeek, enumrPos, hp', evalBinOp_add hfi,
      show (Value.int (i : Int)).truthy = true from rfl,  
      List.lookup, hC, hS, fieldsGet_set_self hal]
    refine ⟨_, ⟨by simp [Env.lookup, List.lookup, lookup_filter1, hR], rfl⟩, hRv, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by simp, fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek] at hrecv hmeth harg hdone ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg, hdone]
  · simp only [Int.natCast_zero] at hscan
    simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, 
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, lookup_filter2, env_lookup_filter1, ivarSet, ivarSetO, curRef, ctorKey, selfKey, hC, hS, hf', hEf, List.lookup, enumV, St.setHeap, fieldsGet_set_self hal]
    have hfi : Fits c.mode ((0 : Int) + 1) := by have := hfits 1 (by omega); simpa using this
    have hp' : Env.lookup fs "@%pos" = .nil := hp
    simp [lookup_filter2, env_lookup_set_ite, enumrHasPeek, enumrPeek, enumrPos, hp', evalBinOp_add hfi, 
      List.lookup, hC, hS, fieldsGet_set_self hal]
    refine ⟨_, ⟨by simp [Env.lookup, List.lookup, lookup_filter1, hR], rfl⟩, hRv, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by simp, fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek] at hrecv hmeth harg hdone ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg, hdone]

/-- **`next` の一般の仕様（値を `n` 個渡す形 `PackSeqR`）**: 覚えた値がなく、位置 `i` が長さ `n` より小さければ、`next` は、回し直したあとの
ヒープ `st.heap ++ t` で `R i` を満たす値 `v` を返し、位置を `i + 1` に進める（`enum_next_u` の系）。 -/
theorem enum_next_r {ms : Methods} {k a d i n : Nat} {r m g : Value} {R : Nat → Heap → Value → Prop} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hE : EnumSt st.heap a r m g i none) (hpack : PackSeqR ms c st.heap a d n R) (hok : NextOkNilD ms st.heap a d)
    (hi : i < n) (hm : c.mode = .cruby ∨ n < 9223372036854775807) :
    ∃ v t st', table ms (k + d + 3) "Enumerator#next" [.ref "Enumerator" a] c st = (.ok v, st') ∧ R i (st.heap ++ t) v ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧ EnumSt st'.heap a r m g (i + 1) none ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ q, q ≠ a → st'.heap[q]? = (st.heap ++ t)[q]? :=
  enum_next_u hms hE (packSeqU_of_packSeqR hpack hi) hok (hm.imp id (fun h => by omega))

theorem fits_of_n {m : IntMode} {n : Nat} (hm : m = .cruby ∨ n < 9223372036854775807) :
    ∀ j : Nat, j ≤ n → Fits m (j : Int) := fun j hj =>
  fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)

/-- **最後まで回った `next`**（ヒープが伸びてよい形）: 位置 `i` が長さ `n` 以上なら、`next` は StopIteration で、終わった印を立てる。 -/
theorem enum_next_end_r {ms : Methods} {k a d i n : Nat} {r m g : Value} {R : Nat → Heap → Value → Prop} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hE : EnumSt st.heap a r m g i none) (hpack : PackSeqR ms c st.heap a d n R) (hok : NextOkNilD ms st.heap a d)
    (hi : n ≤ i) (hm : c.mode = .cruby ∨ n < 9223372036854775807) :
    ∃ t res st', table ms (k + d + 3) "Enumerator#next" [.ref "Enumerator" a] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧ EnumDone st'.heap a r m g ∧
      enumResultOf st'.heap a = res ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ q, q ≠ a → st'.heap[q]? = (st.heap ++ t)[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, harg, hpos, hdone, hpeek⟩ := hE
  simp only at hpeek
  have hfits := fits_of_n hm
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#next" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_next, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hok := hok (k + 1) c { env := [(selfKey, Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } rfl
  simp only [selfKey, show k + 1 + d + 1 = k + d + 2 by omega] at hok
  obtain ⟨E, v, t, hscan, hF, hS, hC⟩ := enum_scan_end_r (k := k) (st := st) hpack hi hfits
  simp [enumrScanBody, denote, rubym, enumX, enumY, enumI, enumF, enumR, enumrK, cmpVar, selfKey] at hscan hF hS
  simp only [ctorKey] at hC
  have hEf : E.lookup "%f" = .bool false := by simp [env_lookup_eq, hF]
  have hf' := fieldsGet_append_list hf t
  have hal := fieldsGet_lt hf'
  refine ⟨t, ?_⟩
  rcases hpos with hp | ⟨rfl, hp⟩
  · simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, show (Value.int (i : Int)).truthy = true from rfl,
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, env_lookup_filter1, ivarSet, ivarSetO, ivar, ivarO, curRef, ctorKey, selfKey, hC, hS, hf', List.lookup, enumV,
      St.setHeap, fieldsGet_set_self hal, stopIterRE, strLit, evalStr, denote, rubym, denoteArgs_cons,
      denoteArgs_nil, evalSend_stop_iteration, liftE, hEf]
    refine ⟨v, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_⟩,
      by simp [enumResultOf, fieldsGet_set_self hal, env_lookup_set_ite, enumrResult], by simp,
      fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrDone] at hrecv hmeth harg ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg]
  · simp only [Int.natCast_zero] at hscan
    simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, 
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, env_lookup_filter1, ivarSet, ivarSetO, ivar, ivarO, curRef, ctorKey, selfKey, hC, hS, hf', List.lookup, enumV,
      St.setHeap, fieldsGet_set_self hal, stopIterRE, strLit, evalStr, denote, rubym, denoteArgs_cons,
      denoteArgs_nil, evalSend_stop_iteration, liftE, hEf]
    refine ⟨v, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_⟩,
      by simp [enumResultOf, fieldsGet_set_self hal, env_lookup_set_ite, enumrResult], by simp,
      fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrDone] at hrecv hmeth harg ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg]

/-- **`peek` の一般の仕様（ヒープが伸びてよい形、段階85 で `PackSeqU` に一般化）**: 覚えた値がなく、`%each_pack` が `i` 番目までに止まる形なら、`peek` は、回し直したあとの
ヒープ `st.heap ++ t` で `R i` を満たす値 `v` を返して覚える（位置は進めない。続く `next` は同じ値を返す: `enum_next_peeked`）。 -/
theorem enum_peek_u {ms : Methods} {k a d i : Nat} {r m g : Value} {R : Nat → Heap → Value → Prop} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hE : EnumSt st.heap a r m g i none) (hpack : PackSeqU ms c st.heap a d i R) (hok : NextOkNilD ms st.heap a d)
    (hm : c.mode = .cruby ∨ i + 1 < 9223372036854775807) :
    ∃ v t st', table ms (k + d + 3) "Enumerator#peek" [.ref "Enumerator" a] c st = (.ok v, st') ∧ R i (st.heap ++ t) v ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧ EnumSt st'.heap a r m g i (some v) ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ q, q ≠ a → st'.heap[q]? = (st.heap ++ t)[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, harg, hpos, hdone, hpeek⟩ := hE
  simp only at hpeek
  have hfits := fits_of_n hm
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#peek" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_peek, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrFetchE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hok := hok (k + 1) c { env := [(selfKey, Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } rfl
  simp only [selfKey, show k + 1 + d + 1 = k + d + 2 by omega] at hok
  obtain ⟨E, v, t, hscan, hF, hR, hRv, hS, hC⟩ := enum_scan_u (k := k) (st := st) hpack (fun m hm => hfits m (by omega))
  simp [enumrScanBody, denote, rubym, enumX, enumY, enumI, enumF, enumR, enumrK, cmpVar, selfKey] at hscan hF hR hS
  simp only [ctorKey] at hC
  have hEf : E.lookup "%f" = .bool true := by simp [env_lookup_eq, hF]
  have hEr : E.lookup "%r" = v := by simp [env_lookup_eq, hR]
  have hf' := fieldsGet_append_list hf t
  have hal := fieldsGet_lt hf'
  have hEr2 : Env.lookup (("%res", Value.nil) :: List.filter (fun x => x.fst != "%res") E) "%r" = v := by
    simp [Env.lookup, List.lookup, lookup_filter1, hR]
  refine ⟨v, t, ?_⟩
  rcases hpos with hp | ⟨rfl, hp⟩
  · simp [enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, show (Value.int (i : Int)).truthy = true from rfl,
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, env_lookup_filter1, ivarSet, ivarSetO, curRef, ctorKey, selfKey, hC, hS, hf', hEf, hEr2, List.lookup, St.setHeap, fieldsGet_set_self hal]
    refine ⟨hRv, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, enumrPeek] at hrecv hmeth harg hdone hp ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg, hdone, hp]
  · simp only [Int.natCast_zero] at hscan
    simp [enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, 
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, env_lookup_filter1, ivarSet, ivarSetO, curRef, ctorKey, selfKey, hC, hS, hf', hEf, hEr2, List.lookup, St.setHeap, fieldsGet_set_self hal]
    refine ⟨hRv, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, enumrPeek] at hrecv hmeth harg hdone hp ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg, hdone, hp]

/-- **`peek` の一般の仕様（値を `n` 個渡す形 `PackSeqR`）**: 位置 `i` が長さ `n` より小さければ、`peek` は `R i` を満たす値を返して覚える
（`enum_peek_u` の系）。 -/
theorem enum_peek_r {ms : Methods} {k a d i n : Nat} {r m g : Value} {R : Nat → Heap → Value → Prop} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hE : EnumSt st.heap a r m g i none) (hpack : PackSeqR ms c st.heap a d n R) (hok : NextOkNilD ms st.heap a d)
    (hi : i < n) (hm : c.mode = .cruby ∨ n < 9223372036854775807) :
    ∃ v t st', table ms (k + d + 3) "Enumerator#peek" [.ref "Enumerator" a] c st = (.ok v, st') ∧ R i (st.heap ++ t) v ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧ EnumSt st'.heap a r m g i (some v) ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ q, q ≠ a → st'.heap[q]? = (st.heap ++ t)[q]? :=
  enum_peek_u hms hE (packSeqU_of_packSeqR hpack hi) hok (hm.imp id (fun h => by omega))

/-- **最後まで回った `peek`**（ヒープが伸びてよい形）: 位置 `i` が長さ `n` 以上なら、`peek` は StopIteration で、終わった印を立てる。 -/
theorem enum_peek_end_r {ms : Methods} {k a d i n : Nat} {r m g : Value} {R : Nat → Heap → Value → Prop} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hE : EnumSt st.heap a r m g i none) (hpack : PackSeqR ms c st.heap a d n R) (hok : NextOkNilD ms st.heap a d)
    (hi : n ≤ i) (hm : c.mode = .cruby ∨ n < 9223372036854775807) :
    ∃ t res st', table ms (k + d + 3) "Enumerator#peek" [.ref "Enumerator" a] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧ EnumDone st'.heap a r m g ∧
      enumResultOf st'.heap a = res ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ q, q ≠ a → st'.heap[q]? = (st.heap ++ t)[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, harg, hpos, hdone, hpeek⟩ := hE
  simp only at hpeek
  have hfits := fits_of_n hm
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#peek" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_peek, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrFetchE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hok := hok (k + 1) c { env := [(selfKey, Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } rfl
  simp only [selfKey, show k + 1 + d + 1 = k + d + 2 by omega] at hok
  obtain ⟨E, v, t, hscan, hF, hS, hC⟩ := enum_scan_end_r (k := k) (st := st) hpack hi hfits
  simp [enumrScanBody, denote, rubym, enumX, enumY, enumI, enumF, enumR, enumrK, cmpVar, selfKey] at hscan hF hS
  simp only [ctorKey] at hC
  have hEf : E.lookup "%f" = .bool false := by simp [env_lookup_eq, hF]
  have hf' := fieldsGet_append_list hf t
  have hal := fieldsGet_lt hf'
  refine ⟨t, ?_⟩
  rcases hpos with hp | ⟨rfl, hp⟩
  · simp [enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, show (Value.int (i : Int)).truthy = true from rfl,
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, env_lookup_filter1, ivarSet, ivarSetO, ivar, ivarO, curRef, ctorKey, selfKey, hC, hS, hf', List.lookup, 
      St.setHeap, fieldsGet_set_self hal, stopIterRE, strLit, evalStr, denote, rubym, denoteArgs_cons,
      denoteArgs_nil, evalSend_stop_iteration, liftE, hEf]
    refine ⟨v, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_⟩,
      by simp [enumResultOf, fieldsGet_set_self hal, env_lookup_set_ite, enumrResult], by simp,
      fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrDone] at hrecv hmeth harg ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg]
  · simp only [Int.natCast_zero] at hscan
    simp [enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, 
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, env_lookup_filter1, ivarSet, ivarSetO, ivar, ivarO, curRef, ctorKey, selfKey, hC, hS, hf', List.lookup, 
      St.setHeap, fieldsGet_set_self hal, stopIterRE, strLit, evalStr, denote, rubym, denoteArgs_cons,
      denoteArgs_nil, evalSend_stop_iteration, liftE, hEf]
    refine ⟨v, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_⟩,
      by simp [enumResultOf, fieldsGet_set_self hal, env_lookup_set_ite, enumrResult], by simp,
      fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrDone] at hrecv hmeth harg ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg]

/-! ## 値の列がヒープによらない Enumerator（配列・Range・Integer・String）の `PackSeqR`

段階52〜54 の `%each_pack` の補題は、ブロックの前後でヒープが変わらない形だった。`with_index` で重ねると、元の Enumerator の
`%each_pack` に渡すブロック（`with_index` の本体）がヒープの末尾に組の配列を足すので、ヒープが伸びてよい形で示し直す。 -/

/-- 値の列 `ys`（ヒープによらない）を `PackSeqR` の形にしたもの。 -/
def seqR (ys : List Value) : Nat → Heap → Value → Prop := fun i _ v => ∃ hi : i < ys.length, v = ys[i]

/-- 配列の `each` の Enumerator の `%each_pack`（ヒープが伸びてよい形）: 配列の要素を順に渡す（`arr_enum_pack_stops` の一般化）。 -/
theorem arr_packSeqR {ms : Methods} {a b : Nat} {fs : List (String × Value)} {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel) :
    PackSeqR ms c h a 0 ys.length (seqR ys) := by
  intro k y st J Q hh hJ hJh h0 hy
  subst hh
  simp only [Nat.add_zero]
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%each_pack&" (by decide)
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName]
  rw [builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, enumrKinds, enumrCallE, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs : caseSelect c.mode (Value.sym "each") ([CasePat.sym "each"] :: List.map (fun k => [CasePat.sym k.fst]) (enumrKinds.tail)) = .ok 0 := by
    cases c.mode <;> rfl
  simp only [enumrKinds, List.map, List.tail] at hcs
  simp only [denoteList, pickM]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, denoteArgs_nil, List.lookup]
  rw [sendBlock_array]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let c' : Ctx := { mode := c.mode, fuel := c.fuel, blk := some y }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM [enumX] [enumX, enumY] (do let l ← denoteArgs (table ms (k + 1)) [Expr.var enumX]; yieldM l)).run ws c' s
  let I : Nat → St → Prop := fun i s => J i s ∧ (∃ t, s.heap = st.heap ++ t) ∧ s.env = P0
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ Q e s
  have hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', blk [ys[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [ys[i]] s = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨hJs, hhs, hes⟩
    have hJ1 := hJ i s (P0.set enumX ys[i]) hJs
    have hmk : List.lookup blockMarker (P0.set enumX ys[i]) = some (.bool true) := by
      simp [P0, Env.set, List.lookup, blockMarker, enumX]
    rcases hy i hi _ ys[i] hJ1 hhs ⟨hi, rfl⟩ with ⟨v, s', h1, he1, ⟨t2, hh1⟩, hJ2⟩ | ⟨d, w, s', h1, -, hQ⟩
    · left
      obtain ⟨t1, ht1⟩ := hhs
      refine ⟨v, { s' with env := P0 }, ?_, hJ _ _ _ hJ2, ⟨t1 ++ t2, by simp [hh1, ht1]⟩, rfl⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
      rw [he1]; simp [P0, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      refine ⟨_, _, ?_, d, w, rfl, hQ⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
  rcases each_arr_stops (mode := c.mode) (bound := c.fuel) (st := { env := P0, out := st.out, heap := st.heap, frames := st.frames })
      I Q' (fun i s hs => by obtain ⟨t, ht⟩ := hs.2.1; rw [ht]; exact arrGet_append_list ha t) hstep hfuel
      (show I 0 _ from ⟨hJ 0 st P0 h0, ⟨[], by simp⟩, rfl⟩) with
    ⟨s', h, hJ', hh', -⟩ | ⟨e, s', h, d, w, rfl, hQ⟩
  · refine ⟨.ok (.ref "Array" b), { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hh', ?_⟩⟩
    · show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
        | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
      rw [h]; rfl
    · exact hJ _ _ _ hJ'
  · refine ⟨_, _, ?_, .inr ⟨_, rfl, hQ⟩⟩
    show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
        | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
    rw [h]; rfl

/-- Range の `each` の Enumerator の `%each_pack`（ヒープが伸びてよい形）。 -/
theorem range_packSeqR {ms : Methods} {a : Nat} {lo up : Int} {x : Bool} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (hfuel : rangeLen lo up x < c.fuel) :
    PackSeqR ms c h a 0 (rangeVals lo up x).length (seqR (rangeVals lo up x)) := by
  intro k y st J Q hh hJ hJh h0 hy
  subst hh
  simp only [Nat.add_zero]
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%each_pack&" (by decide)
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName]
  rw [builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, enumrKinds, enumrCallE, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs : caseSelect c.mode (Value.sym "each") ([CasePat.sym "each"] :: List.map (fun k => [CasePat.sym k.fst]) (enumrKinds.tail)) = .ok 0 := by
    cases c.mode <;> rfl
  simp only [enumrKinds, List.map, List.tail] at hcs
  simp only [denoteList, pickM]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, denoteArgs_nil, List.lookup]
  rw [sendBlock_range]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let c' : Ctx := { mode := c.mode, fuel := c.fuel, blk := some y }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM [enumX] [enumX, enumY] (do let l ← denoteArgs (table ms (k + 1)) [Expr.var enumX]; yieldM l)).run ws c' s
  let I : Nat → St → Prop := fun i s => J i s ∧ (∃ t, s.heap = st.heap ++ t) ∧ s.env = P0
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ Q e s
  have hstep : ∀ i (hi : i < rangeLen lo up x) s, I i s →
      (∃ v s', blk [.int (lo + i)] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [.int (lo + i)] s = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨hJs, hhs, hes⟩
    have hi' : i < (rangeVals lo up x).length := by simpa using hi
    have hJ1 := hJ i s (P0.set enumX (.int (lo + i))) hJs
    have hmk : List.lookup blockMarker (P0.set enumX (.int (lo + i))) = some (.bool true) := by
      simp [P0, Env.set, List.lookup, blockMarker, enumX]
    have hyi := hy i hi' _ _ hJ1 hhs ⟨hi', rfl⟩
    simp only [rangeVals_getElem] at hyi
    rcases hyi with ⟨v, s', h1, he1, ⟨t2, hh1⟩, hJ2⟩ | ⟨d, w, s', h1, -, hQ⟩
    · left
      obtain ⟨t1, ht1⟩ := hhs
      refine ⟨v, { s' with env := P0 }, ?_, hJ _ _ _ hJ2, ⟨t1 ++ t2, by simp [hh1, ht1]⟩, rfl⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
      rw [he1]; simp [P0, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      refine ⟨_, _, ?_, d, w, rfl, hQ⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
  rcases each_range_stops (mode := c.mode) (bound := c.fuel) (st := { env := P0, out := st.out, heap := st.heap, frames := st.frames })
      I Q' hstep hfuel (show I 0 _ from ⟨hJ 0 st P0 h0, ⟨[], by simp⟩, rfl⟩) with
    ⟨s', h, hJ', hh', -⟩ | ⟨e, s', h, d, w, rfl, hQ⟩
  · refine ⟨.ok (.range lo up x), { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hh', ?_⟩⟩
    · show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
        | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
      rw [h]; rfl
    · simpa using hJ _ _ st.env hJ'
  · refine ⟨_, _, ?_, .inr ⟨_, rfl, hQ⟩⟩
    show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
        | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
    rw [h]; rfl

/-- **`%each_pack` の一般の形（ヒープが伸びてよい形）**: `seq_enum_pack_stops` の一般化。 -/
theorem seq_enum_pack_r {ms : Methods} {k a j : Nat} {f : String} {fs : List (String × Value)} {c : Ctx} {v : Value}
    {nxt : Nat → St → Option Value} {ys : List Value}
    (hms : EnumrFree ms) (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hf : fieldsGet st.heap a = some fs) (hmeth : Env.lookup fs enumrMeth = .sym f)
    (hj : j < (enumrKinds.map (enumrCallE true)).length)
    (hcs : caseSelect c.mode (Value.sym f) (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok j)
    (hrun : ∀ y' : Blk, denote (table ms (k + 1)) ((enumrKinds.map (enumrCallE true))[j]'hj) { mode := c.mode, fuel := c.fuel, blk := some y' }
        { env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } =
      catchBrkO (blockLoop (packBlk ms k c y') nxt 0 c.fuel
        { env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames })
        (fun _ st' => (.ok v, st')))
    (hnx : ∀ i s, nxt i s = ys[i]?) (hfuel : ys.length < c.fuel)
    (hJ : ∀ i s (e : Env), J i s → J i { s with env := e }) (h0 : J 0 st)
    (hy : ∀ i (hi : i < ys.length) s, J i s → (∃ t, s.heap = st.heap ++ t) →
      (∃ v' s', y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') ∨
      (∃ d w s', y [ys[i]] s = (.error (.brkOut d w), s') ∧ Q (.brkOut d w) s')) :
    ∃ r s', table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ (∃ t, s'.heap = st.heap ++ t) ∧ J ys.length s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%each_pack&" (by decide)
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName]
  rw [builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  simp only [hcs, caseO, pickM_denoteList_append _ _ _ j hj, hrun]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let blk := packBlk ms k c y
  let I : Nat → St → Prop := fun i s => J i s ∧ (∃ t, s.heap = st.heap ++ t) ∧ s.env = P0
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ Q e s
  have hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', blk [ys[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [ys[i]] s = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨hJs, hhs, hes⟩
    have hJ1 := hJ i s (P0.set enumX ys[i]) hJs
    have hmk : List.lookup blockMarker (P0.set enumX ys[i]) = some (.bool true) := by
      simp [P0, Env.set, List.lookup, blockMarker, enumX]
    rcases hy i hi _ hJ1 hhs with ⟨v, s', h1, he1, ⟨t2, hh1⟩, hJ2⟩ | ⟨d, w, s', h1, hQ⟩
    · left
      obtain ⟨t1, ht1⟩ := hhs
      refine ⟨v, { s' with env := P0 }, ?_, hJ _ _ _ hJ2, ⟨t1 ++ t2, by simp [hh1, ht1]⟩, rfl⟩
      simp [blk, packBlk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, h1, Env.lookup_set_self]
      rw [he1]; simp [P0, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      refine ⟨_, _, ?_, d, w, rfl, hQ⟩
      simp [blk, packBlk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, h1, Env.lookup_set_self]
  rcases blockLoop_seq_stops hnx I Q' hstep c.fuel 0 { env := P0, out := st.out, heap := st.heap, frames := st.frames }
      (by omega) (by omega) (show I 0 _ from ⟨hJ 0 st P0 h0, ⟨[], by simp⟩, rfl⟩) with
    ⟨ws, s', h, hJ', hh', -⟩ | ⟨e, s', h, d, w, rfl, hQ⟩
  · refine ⟨.ok v, { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hh', ?_⟩⟩
    · simp only [blk, P0] at h; simp only [h, catchBrkO]; rfl
    · simpa using hJ _ _ st.env hJ'
  · refine ⟨_, _, ?_, .inr ⟨_, rfl, hQ⟩⟩
    simp only [blk, P0] at h; simp only [h]; rfl

theorem times_packSeqR {ms : Methods} {a : Nat} {n : Int} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .int n)
    (hmeth : Env.lookup fs enumrMeth = .sym "times") (hfuel : (timesVals n).length < c.fuel) :
    PackSeqR ms c h a 0 (timesVals n).length (seqR (timesVals n)) := by
  intro k y st J Q hh hJ _ h0 hy
  subst hh
  simp only [Nat.add_zero]
  refine seq_enum_pack_r (j := 13) (nxt := timesNext n) (v := .int n) hms y st J Q hf hmeth (by decide)
    (by cases c.mode <;> rfl) ?_ (timesNext_eq n) hfuel hJ h0 (fun i hi s hJs hs => (hy i hi s _ hJs hs ⟨hi, rfl⟩).imp id (fun ⟨d, w, s', h1, _, hQ⟩ => ⟨d, w, s', h1, hQ⟩))
  intro y'
  simp [enumrKinds, enumrCallE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, denoteArgs_nil, List.lookup]
  rfl

theorem upto_packSeqR {ms : Methods} {a : Nat} {n m : Int} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .int n)
    (hmeth : Env.lookup fs enumrMeth = .sym "upto") (harg : Env.lookup fs enumrArg = .int m)
    (hfuel : rangeLen n m false < c.fuel) :
    PackSeqR ms c h a 0 (rangeVals n m false).length (seqR (rangeVals n m false)) := by
  intro k y st J Q hh hJ _ h0 hy
  subst hh
  simp only [Nat.add_zero]
  refine seq_enum_pack_r (j := 14) (nxt := rangeNext n m false) (v := .int n) hms y st J Q hf hmeth (by decide)
    (by cases c.mode <;> rfl) ?_ (rangeNext_eq n m false) (by simpa using hfuel) hJ h0
    (fun i hi s hJs hs => (hy i hi s _ hJs hs ⟨hi, rfl⟩).imp id (fun ⟨d, w, s', h1, _, hQ⟩ => ⟨d, w, s', h1, hQ⟩))
  intro y'
  simp [enumrKinds, enumrCallE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg, denoteArgs_nil,
    denoteArgs_cons, List.lookup]
  rfl

theorem downto_packSeqR {ms : Methods} {a : Nat} {n m : Int} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .int n)
    (hmeth : Env.lookup fs enumrMeth = .sym "downto") (harg : Env.lookup fs enumrArg = .int m)
    (hfuel : downLen n m < c.fuel) :
    PackSeqR ms c h a 0 (downVals n m).length (seqR (downVals n m)) := by
  intro k y st J Q hh hJ _ h0 hy
  subst hh
  simp only [Nat.add_zero]
  refine seq_enum_pack_r (j := 15) (nxt := downNext n m) (v := .int n) hms y st J Q hf hmeth (by decide)
    (by cases c.mode <;> rfl) ?_ (downNext_eq n m) (by simpa using hfuel) hJ h0
    (fun i hi s hJs hs => (hy i hi s _ hJs hs ⟨hi, rfl⟩).imp id (fun ⟨d, w, s', h1, _, hQ⟩ => ⟨d, w, s', h1, hQ⟩))
  intro y'
  simp [enumrKinds, enumrCallE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg, denoteArgs_nil,
    denoteArgs_cons, List.lookup]
  rfl

theorem char_packSeqR {ms : Methods} {a : Nat} {str : String} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .str str)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_char") (hfuel : (strChars str).length < c.fuel) :
    PackSeqR ms c h a 0 (charVals str).length (seqR (charVals str)) := by
  intro k y st J Q hh hJ _ h0 hy
  subst hh
  simp only [Nat.add_zero]
  refine seq_enum_pack_r (j := 16) (nxt := charNext str) (v := .str str) hms y st J Q hf hmeth (by decide)
    (by cases c.mode <;> rfl) ?_ (charNext_eq str) (by simpa using hfuel) hJ h0
    (fun i hi s hJs hs => (hy i hi s _ hJs hs ⟨hi, rfl⟩).imp id (fun ⟨d, w, s', h1, _, hQ⟩ => ⟨d, w, s', h1, hQ⟩))
  intro y'
  simp [enumrKinds, enumrCallE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, denoteArgs_nil,
    List.lookup]
  rfl

/-! ## `with_index` で重ねた Enumerator

`e.with_index(off)` の Enumerator（番地 `a`。レシーバは元の Enumerator `b`、覚えたメソッドは `with_index`、引数は `off`）の
`%each_pack` は、`b.with_index(off) { |x, i| yield [[x, i]] }` を呼ぶ。`with_index` の本体（`enumrWithIndexE`）は
`b.%each_pack { |x| y = yield(x, %i); %i += 1; y }` なので、元の Enumerator が `i` 番目に渡す値 `x` について、新しい配列
`[x, off + i]` をヒープの末尾に置いて渡す。呼び出しは3段（`%each_pack` → `with_index` → 元の `%each_pack`）になるので、
深さの余裕 `d` は 2 増える。 -/

/-- `R` がヒープの末尾に足しても保たれる。 -/
def RMono (R : Nat → Heap → Value → Prop) : Prop := ∀ i H t v, R i H v → R i (H ++ t) v

/-- `with_index(off)` の Enumerator が `i` 番目に渡す値: ヒープの番地 `p`（`lo` 以上。回し直すたびに新しく置く）の配列 `[x, off + i]` で、
`x` は元の Enumerator が `i` 番目に渡す値。 -/
def wiR (R0 : Nat → Heap → Value → Prop) (off : Int) (lo : Nat) : Nat → Heap → Value → Prop :=
  fun i H v => ∃ p x, v = .ref "Array" p ∧ lo ≤ p ∧ arrGet H p = some [x, .int (off + i)] ∧ R0 i H x

theorem builtinEnumTarget_withIndex :
    builtinEnumTarget? "Enumerator#with_index&" = some (enumMethod "Enumerator" "with_index" [cmpA] [enumOptU] (enumrWithIndexE (.ite (.var enumU) (.int 0) (.var cmpA))), true) := by
  with_unfolding_all rfl

/-- **`with_index(off)` の Enumerator の `%each_pack`**: 元の Enumerator `b` が `PackSeqR`（深さ `d`、値 `R0`）を満たし、`R0` が
ヒープの末尾に足しても保たれ、添字 `off + j` が整数のモードに収まるなら、`with_index(off)` の Enumerator も `PackSeqR`
（深さ `d + 2`、値 `wiR R0 off h.length`）を満たす。 -/
theorem wi_packSeqR {ms : Methods} {a b d n : Nat} {off : Int} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {R0 : Nat → Heap → Value → Prop}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "with_index") (harg : Env.lookup fs enumrArg = .int off)
    (hb : PackSeqR ms c h b d n R0) (hmono : RMono R0) (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (off + j)) :
    PackSeqR ms c h a (d + 2) n (wiR R0 off h.length) := by
  intro k y st J Q hh hJ hJh h0 hy
  subst hh
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%each_pack&" (by decide)
  rw [show k + (d + 2) + 2 = (k + d + 3) + 1 by omega, table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName]
  rw [builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs : caseSelect c.mode (Value.sym "with_index") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 17 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 17 (by decide)]
  simp [enumrKinds, enumrCallE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg, denoteArgs_cons, denoteArgs_nil, List.lookup]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  generalize hY : yieldBlkO _ _ _ = Y
  obtain ⟨w1, w2, w3⟩ := hwi
  simp only [callBlockO]
  rw [show k + d + 3 = (k + d + 2) + 1 by omega, table_succ]
  simp only [blockName, methodKey] at w1 w2 w3 ⊢
  simp [invokeO, w1, w2, w3, procCallName]
  rw [builtinEnumTarget_withIndex]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  have hpr2 : (enumrWithIndexE ((Expr.var enumU).ite (Expr.int 0) (Expr.var cmpA))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [enumrWithIndexE, denote, rubym, selfKey, cmpA, enumU, blockGivenM, blockMarker, isAM]
  simp [enumI, Env.set, Env.lookup, List.lookup, List.filter, selfVal, evalSelf, liftE, denoteArgs_nil]
  simp [selfKey]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  generalize hY2 : yieldBlkO _ _ _ = Y2
  simp only [callBlockO]
  let W1 : Env := [("%i", Value.int off), ("%block", Value.bool true), ("self", Value.ref "Enumerator" b), ("%a", Value.int off)]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let S2 : St := { env := W1, out := st.out, heap := st.heap, frames := W1 :: P0 :: st.frames }
  let J' : Nat → St → Prop := fun i s => i ≤ n ∧ ∃ W P F, s.frames = W :: P :: F ∧
    List.lookup "%i" W = some (.int (off + i)) ∧ List.lookup "%block" W = some (.bool true) ∧
    List.lookup enumX W = none ∧ List.lookup enumY W = none ∧ List.lookup cmpVar W = none ∧
    List.lookup "%block" P = some (.bool true) ∧ List.lookup enumX P = none ∧ List.lookup enumY P = none ∧
    J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧ Q e s
  have hstep : ∀ i (_ : i < n) s v, J' i s → (∃ t, s.heap = st.heap ++ t) → R0 i s.heap v →
      (∃ v' s', Y2 [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J' (i + 1) s') ∨
      (∃ d w s', Y2 [v] s = (.error (.brkOut d w), s') ∧ d < S2.frames.length ∧ Q' (.brkOut d w) s') := by
    intro i hi s v ⟨hin, W, P, F, hsf, hWi, hWb, hWx, hWy, hWc, hPb, hPx, hPy, hJF⟩ ⟨t, ht⟩ hR
    let arrO : HeapObj := .arr [v, .int (off + i)]
    let Ey : Env := (P.set enumX v).set enumY (.int (off + i))
    let Sy : St := { env := Ey, out := s.out, heap := s.heap ++ [arrO], frames := F }
    have hJy : J i Sy := by
      have := hJh i _ [arrO] (hJ i _ Ey hJF)
      exact this
    have hRy : wiR R0 off st.heap.length i Sy.heap (.ref "Array" s.heap.length) := by
      refine ⟨s.heap.length, v, rfl, by simp [ht], by simp [Sy, arrO], hmono _ _ _ _ hR⟩
    have hYv : ∀ r : Outcome Value, y [.ref "Array" s.heap.length] Sy = r →
        Y [v, .int (off + i)] { env := W.set enumX v, out := s.out, heap := s.heap, frames := P :: F } =
          excO (fun s1 => { s1 with env := W.set enumX v, frames := restoreVars P [enumX, enumY] s1.env :: s1.frames })
            (handleO (retToO (.retOut F.length) r)
              (fun u s1 => (.ok u, { s1 with env := W.set enumX v, frames := restoreVars P [enumX, enumY] s1.env :: s1.frames }))
              (fun u s1 => (.error (.brkOut F.length u), { s1 with env := W.set enumX v, frames := restoreVars P [enumX, enumY] s1.env :: s1.frames }))) := by
      intro r hr
      subst hY hr
      rw [yieldBlkO_cons rfl]
      have hb1 : List.lookup blockMarker ((P.set enumX v).set enumY (Value.int (off + i))) = some (.bool true) := by
        simp [lookup_set_ite, blockMarker, enumX, enumY]; simpa [blockMarker] using hPb
      have hx1 : ((P.set enumX v).set enumY (Value.int (off + i))).lookup enumX = v := by
        rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self]
      simp [blockM, bindParams, yieldArgs, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, arrLit, allocO, yieldM, yieldO,
        hb1, hx1]
      rfl
    have hWb' : List.lookup blockMarker (W.set enumX v) = some (.bool true) := by
      simp [lookup_set_ite, blockMarker, enumX]; simpa [blockMarker] using hWb
    have hWi' : (W.set enumX v).lookup "%i" = .int (off + i) := by
      rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [env_lookup_eq, hWi]
    have hfi : Fits c.mode (off + i + 1) := by have := hfit (i + 1) (by omega); simpa [Int.add_assoc] using this
    have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    rcases hy i hi Sy (.ref "Array" s.heap.length) hJy ⟨t ++ [arrO], by simp [Sy, ht]⟩ hRy with
      ⟨v', s', h1, he1, ⟨t2, hh1⟩, hJ1⟩ | ⟨dd, w, s', h1, hdd, hQ⟩
    · left
      have hYc := hYv _ h1
      simp only [retToO_ok, handleO_ok, excO_ok] at hYc
      subst hY2
      rw [yieldBlkO_cons hsf]
      simp [blockM, bindParams, yieldArgs_one, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, yieldM, yieldO, hWb', hWi', hYc,
        assign_run, binop, binopO]
      have hWi2 : ((W.set enumX v).set enumY v').lookup "%i" = .int (off + i) := by
        rw [Env.lookup_set_of_ne _ _ (by decide), hWi']
      simp [hWi2, evalBinOp_add hfi, liftE, Env.lookup_set_of_ne _ _ (show enumY ≠ "%i" by decide), Env.lookup_set_self]
      have hJ1' : J (i + 1) { s' with env := s.env } := hJ _ _ _ hJ1
      refine ⟨_, _, ⟨rfl, rfl⟩, rfl, ⟨arrO :: t2, by simp [hh1, Sy]⟩, by omega, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hJ1'⟩
      all_goals simp only [restoreVars, hWx, hWy, hWc, hPx, hPy, he1, Sy, Ey]
      all_goals simp only [lookup_filter_ite, lookup_set_ite]
      all_goals simp [enumX, enumY, cmpVar]
      all_goals first | omega | exact hWb | exact hPb
    · right
      have hYc := hYv _ h1
      simp only [retToO, handleO, excO, excFix] at hYc
      subst hY2
      rw [yieldBlkO_cons hsf]
      simp [blockM, bindParams, yieldArgs_one, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, yieldM, yieldO, hWb', hWi', hYc]
      refine ⟨_, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, by simp [S2]; omega, _, _, rfl, hdd, hQ⟩
  have hJ0 : J' 0 S2 := ⟨Nat.zero_le _, W1, P0, st.frames, rfl, by simp [W1], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hJ 0 st W1 h0⟩
  have hJe : ∀ i s (e : Env), J' i s → J' i { s with env := e } := by
    intro i s e ⟨hin, W, P, F, hsf, r1, r2, r3, r4, r5, r6, r7, r8, hJF⟩
    exact ⟨hin, W, P, F, hsf, r1, r2, r3, r4, r5, r6, r7, r8, hJ _ _ e hJF⟩
  have hJt : ∀ i s (t : Heap), J' i s → J' i { s with heap := s.heap ++ t } := by
    intro i s t ⟨hin, W, P, F, hsf, r1, r2, r3, r4, r5, r6, r7, r8, hJF⟩
    exact ⟨hin, W, P, F, hsf, r1, r2, r3, r4, r5, r6, r7, r8, hJh _ _ t hJF⟩
  obtain ⟨r, sf, hcall, hcase⟩ := hb k Y2 S2 J' Q' rfl hJe hJt hJ0 hstep
  have hcall' : table ms (k + d + 2) (blockName (methodKey "Enumerator" "%each_pack")) [Value.ref "Enumerator" b]
      { mode := c.mode, fuel := c.fuel, blk := some Y2 }
      { env := W1, out := st.out, heap := st.heap, frames := W1 :: P0 :: st.frames } = (r, sf) := hcall
  rw [hcall']
  rcases hcase with ⟨v', rfl, hse, ⟨t, ht⟩, hin, W, P, F, hsf, -, -, -, -, -, -, -, -, hJF⟩ | ⟨e, rfl, d', w, rfl, hdd, hQ⟩
  · simp [popFrameO, hsf]
    exact ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, ⟨t, ht⟩, hJ _ _ _ hJF⟩⟩
  · have n1 : ¬ d' = st.frames.length + 1 := by omega
    have n2 : ¬ d' = st.frames.length := by omega
    simp [n1, n2]
    exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨_, rfl, hQ⟩⟩

/-- `with_index(off)` の Enumerator の `%next_ok` は、元の Enumerator `b` の `%next_ok` を呼ぶ（深さの余裕が 1 増える）。
段階124 から、覚えたメソッドの名前 `hmeth` を前提にとる（Enumerator を受け手にした `each_slice` などは意味論の対象外にしたため）。 -/
theorem wi_nextOkNil {ms : Methods} {a b d : Nat} {fs : List (String × Value)} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "with_index")
    (hbo : NextOkNilD ms h b d) : NextOkNilD ms h a (d + 1) := by
  intro k c st hh
  subst hh
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%next_ok" (by decide)
  rw [show k + (d + 1) + 1 = (k + d + 1) + 1 by omega, table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_nextOk, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextOkE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have r1 : ("Enumerator" ∈ reservedClassNames) = True := by simp; decide
  have i1 : isAV (Value.ref "Enumerator" b) "Enumerator" = true := by rfl
  simp [enumrNextOkE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, List.lookup, isAM, isAVH, r1, i1,
    denoteArgs_nil]
  rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
  have := hbo k c { env := [("self", Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } rfl
  have hp : patsMatch c.mode (.sym "with_index")
      [CasePat.sym "each_slice", CasePat.sym "each_cons", CasePat.sym "reverse_each"] = .ok false := by
    cases c.mode <;> rfl
  simp [methodKey, this, List.lookup, hf, hmeth, hp, caseO, pickM, denoteList, denote, rubym, catchRetO]

theorem builtinEnumTarget_withIndexNB :
    builtinEnumTarget? "Enumerator#with_index" = some (enumMethod "Enumerator" "with_index" [cmpA] [enumOptU] (enumrWithIndexE (.ite (.var enumU) (.int 0) (.var cmpA))), false) := by
  with_unfolding_all rfl

/-- **`e.with_index(off)`（ブロックなし）は、ヒープの末尾に、`e` の `with_index` を覚えた Enumerator を作る（位置 0）。** -/
theorem with_index_enumr {ms : Methods} {k b : Nat} {off : Int} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Enumerator#with_index") :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Enumerator" b) "with_index" [.int off] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      EnumSt (st.heap ++ [.fields fs]) st.heap.length (.ref "Enumerator" b) (.sym "with_index") (.int off) 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_withIndexNB, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr2 : (enumrWithIndexE ((Expr.var enumU).ite (Expr.int 0) (Expr.var cmpA))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [enumrWithIndexE, denote, rubym, selfKey, cmpA, enumU, blockGivenM, blockMarker, isAM]
  simp [enumI, Env.set, Env.lookup, List.lookup, List.filter, denoteArgs_nil, denoteArgs_cons, newObj, ctorName, methodKey]
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, var, Env.lookup, symLit]
  simp only [table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr3 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr3, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨_, fieldsGet_append_self _ _, ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, Value.truthy]

theorem nextOkNilD_mono {ms : Methods} {h : Heap} {a d : Nat} (hok : NextOkNilD ms h a d) (e : Nat) :
    NextOkNilD ms h a (d + e) := by
  intro k c st hh
  have := hok (k + e) c st hh
  rwa [show k + e + d + 1 = k + (d + e) + 1 by omega] at this

theorem seqR_mono (ys : List Value) : RMono (seqR ys) := fun _ _ _ _ h => h

/-- 配列の `each` の Enumerator の状態から、ヒープが伸びてよい形の前提（`PackSeqR`・`NextOkNilD`）が出る。 -/
theorem arr_enum_srcR {ms : Methods} {a b : Nat} {g : Value} {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hO : EnumObj h a (.ref "Array" b) (.sym "each") g) (ha : arrGet h b = some ys)
    (hfuel : ys.length < c.fuel) : PackSeqR ms c h a 0 ys.length (seqR ys) ∧ NextOkNilD ms h a 0 := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := hO
  exact ⟨arr_packSeqR hms hf hrecv hmeth ha hfuel, nextOkNilD_of (arr_nextOkNil hms hf hrecv hmeth)⟩

/-- Range の `each` の Enumerator の状態から、ヒープが伸びてよい形の前提が出る。 -/
theorem range_enum_srcR {ms : Methods} {a : Nat} {lo up : Int} {x : Bool} {g : Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hO : EnumObj h a (.range lo up x) (.sym "each") g) (hfuel : rangeLen lo up x < c.fuel) :
    PackSeqR ms c h a 0 (rangeVals lo up x).length (seqR (rangeVals lo up x)) ∧ NextOkNilD ms h a 0 := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := hO
  exact ⟨range_packSeqR hms hf hrecv hmeth hfuel, nextOkNilD_of (range_nextOkNil hms hf hrecv)⟩

/-- `n.times` の Enumerator の状態から、ヒープが伸びてよい形の前提が出る。 -/
theorem times_enum_srcR {ms : Methods} {a : Nat} {n : Int} {g : Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hO : EnumObj h a (.int n) (.sym "times") g) (hfuel : n.toNat < c.fuel) :
    PackSeqR ms c h a 0 (timesVals n).length (seqR (timesVals n)) ∧ NextOkNilD ms h a 0 := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := hO
  exact ⟨times_packSeqR hms hf hrecv hmeth (by simpa using hfuel), nextOkNilD_of (plain_nextOkNil hms hf hrecv rfl rfl rfl)⟩

/-- `n.upto(m)` の Enumerator の状態から、ヒープが伸びてよい形の前提が出る。 -/
theorem upto_enum_srcR {ms : Methods} {a : Nat} {n m : Int} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hO : EnumObj h a (.int n) (.sym "upto") (.int m)) (hfuel : rangeLen n m false < c.fuel) :
    PackSeqR ms c h a 0 (rangeVals n m false).length (seqR (rangeVals n m false)) ∧ NextOkNilD ms h a 0 := by
  obtain ⟨fs, hf, hrecv, hmeth, harg⟩ := hO
  exact ⟨upto_packSeqR hms hf hrecv hmeth harg hfuel, nextOkNilD_of (plain_nextOkNil hms hf hrecv rfl rfl rfl)⟩

/-- `n.downto(m)` の Enumerator の状態から、ヒープが伸びてよい形の前提が出る。 -/
theorem downto_enum_srcR {ms : Methods} {a : Nat} {n m : Int} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hO : EnumObj h a (.int n) (.sym "downto") (.int m)) (hfuel : downLen n m < c.fuel) :
    PackSeqR ms c h a 0 (downVals n m).length (seqR (downVals n m)) ∧ NextOkNilD ms h a 0 := by
  obtain ⟨fs, hf, hrecv, hmeth, harg⟩ := hO
  exact ⟨downto_packSeqR hms hf hrecv hmeth harg hfuel, nextOkNilD_of (plain_nextOkNil hms hf hrecv rfl rfl rfl)⟩

/-- `s.each_char` の Enumerator の状態から、ヒープが伸びてよい形の前提が出る。 -/
theorem each_char_enum_srcR {ms : Methods} {a : Nat} {str : String} {g : Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hO : EnumObj h a (.str str) (.sym "each_char") g) (hfuel : (strChars str).length < c.fuel) :
    PackSeqR ms c h a 0 (charVals str).length (seqR (charVals str)) ∧ NextOkNilD ms h a 0 := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := hO
  exact ⟨char_packSeqR hms hf hrecv hmeth hfuel, nextOkNilD_of (plain_nextOkNil hms hf hrecv rfl rfl rfl)⟩

/-- **`with_index(off)` の Enumerator の状態から、`next`・`peek` の一般の仕様の前提が出る**: 元の Enumerator `b` が
`PackSeqR`（深さ `d`）と `NextOkNilD`（深さ `d`）を満たせば、`with_index(off)` の Enumerator は深さ `d + 2` で両方を満たす。 -/
theorem wi_enum_src {ms : Methods} {a b d n : Nat} {off : Int} {c : Ctx} {h : Heap} {R0 : Nat → Heap → Value → Prop}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&")
    (hO : EnumObj h a (.ref "Enumerator" b) (.sym "with_index") (.int off))
    (hb : PackSeqR ms c h b d n R0) (hbo : NextOkNilD ms h b d) (hmono : RMono R0)
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (off + j)) :
    PackSeqR ms c h a (d + 2) n (wiR R0 off h.length) ∧ NextOkNilD ms h a (d + 2) := by
  obtain ⟨fs, hf, hrecv, hmeth, harg⟩ := hO
  exact ⟨wi_packSeqR hms hwi hf hrecv hmeth harg hb hmono hfit, nextOkNilD_mono (wi_nextOkNil hms hf hrecv hmeth hbo) 1⟩

end SpinelSem
