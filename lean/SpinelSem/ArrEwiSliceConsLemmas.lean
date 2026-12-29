import SpinelSem.EnumrCallLemmas
import SpinelSem.EnumrConsFreshLemmas
import SpinelSem.EwiRevEachLemmas

/-!
# 配列・Range の `each_with_index` の Enumerator に重ねた `each_slice`・`each_cons`

docs/decisions/2026-12-13-arr-ewi-slice-cons.md。`h.each_with_index.each_slice(n)`・`each_cons(n)`（`HashEwiSliceConsLemmas`）の受け手を
配列・Range にした形。配列・Range の `each_with_index` の Enumerator の `%each_pack` も、回すたびに新しい配列 `[x, i]` をヒープの末尾に
作って渡すので、これまでの約束（`ewi_pack_stopsE`、値の番地は呼び出しの始まりのヒープより後ろ）を、値の番地がその回の始まりの
ヒープより後ろにある形（`ChunkStopsETXM`）に言い直せば、同じ `enumr_each_slice_stopsETXM`・`enumr_each_cons_stopsETXM` に入れられる。

- `ewi_pack_stopsETXM`: `ewi_pack_stopsE` の `ChunkStopsETXM` 版（回しているあいだだけ書き換える番地はない）
- `arr_ewi_pack_stopsETXM`・`range_ewi_pack_stopsETXM`: 受け手が配列・Range の場合
- `ewiR_stabM`: `ewiR ys M` は、ヒープの `M` より前の番地だけの書き換えで崩れない
- `arr_ewi_slice_chunkStopsETX`・`arr_ewi_cons_chunkStopsETX`: `xs.each_with_index.each_slice(n)`・`each_cons(n)` の Enumerator の
  `%each_pack`。`range_ewi_slice_chunkStopsETX`・`range_ewi_cons_chunkStopsETX` は Range の場合
- `heldArrEwi_at`・`heldArrEwiC_at`: その区切り・窓の `t` 番目の `[x, 番号]`
-/

namespace SpinelSem

/-- **`each_with_index` の Enumerator の `%each_pack`（値の番地をその回の始まりで言う形）**: `ewi_pack_stopsE` の `ChunkStopsETXM` 版。
`i` 番目に渡す組の配列 `[ys[i], i]` は、その回の始まりのヒープより後ろに作った新しい配列（`ewiR ys M`、`M` はその回の始まりのヒープの
長さ）。回しているあいだだけ書き換える番地はない。ブロックは成功して進むか、`break` か例外で抜けてよい。 -/
theorem ewi_pack_stopsETXM {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a lo : Nat} {rv g : Value} {ys : List Value} {c : Ctx}
    {h : Heap} {nxt : Nat → St → Option Value}
    (hms : EnumrFree ms) (haW : ¬ W a) (hO : EnumObj h a rv (.sym "each_with_index") g)
    (hsb : ∀ (call : Callee) (blk : Block) (c' : Ctx) (s : St), sendBlock call rv "each_with_index" [] blk c' s =
      blockSendO c'.mode (fun ws s => blk.run ws c' s) c'.fuel rv "each_with_index" [] s)
    (hidx : ∀ (blk : List Value → St → Outcome Value) (s : St),
      blockSendO c.mode blk c.fuel rv "each_with_index" [] s = eachIdxO blk nxt c.fuel rv s)
    (hnx : ∀ i s, HeapUpd W h s.heap → nxt i s = ys[i]?) (hfuel : ys.length < c.fuel) :
    ChunkStopsETXM B X W (fun _ => False) (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun s => lo ≤ s.heap.length) h ys.length
      (fun i M H v => ewiR ys M i H v) := by
  intro y st J Q hlo hst hJe hJT _ hJ0 hy
  have hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t } :=
    fun i s t hJ => hJT i s _ hJ (HeapUpd.append _ _ _)
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := hO
  have hf' := hst.fieldsGet haW hf
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%each_pack&" (by decide)
  show ∃ r s', table ms ((k + 1) + 1) _ _ _ st = (r, s') ∧ _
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
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  have hcs : caseSelect c.mode (Value.sym "each_with_index") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 9 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 9 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[9]'_ = enumrCallE true ("each_with_index", false, true) from rfl,
    denote_enumrCallE_each_with_index _ rfl hf' hrecv (builtinRecv_of_sendBlock (by simp) hsb)]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv, denoteArgs_nil, List.lookup]
  rw [hsb]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  have hblk : (fun ws s =>
      (blockM [enumX, enumY] [enumX, enumY] (do
        let l ← denoteArgs (table ms (k + 1)) [Expr.arr [Expr.var enumX, Expr.var enumY]]; yieldM l)).run ws
        { mode := c.mode, fuel := c.fuel, blk := some y } s) = ewiBlk ms k c y := rfl
  simp only [hblk, hidx]
  let I : Nat → St → Prop := fun i s => J i s ∧ HeapUpd W h s.heap ∧ lo ≤ s.heap.length ∧ s.env = P0
  let Q' : Error → St → Prop := fun e s => (∀ E : Env, Q e { s with env := E }) ∧
    ((∃ d w, e = .brkOut d w ∧ (B → HeapUpd W h s.heap)) ∨ (∃ cl m rv, e = .exc cl m rv ∧ (X → HeapUpd W h s.heap)))
  have hmk : List.lookup blockMarker P0 = some (.bool true) := rfl
  have hnx' : ∀ i s, I i s → nxt i s = ys[i]? := fun i s ⟨_, hu, _⟩ => hnx i s hu
  have hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', ewiBlk ms k c y [ys[i], .int i] s = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ e s', ewiBlk ms k c y [ys[i], .int i] s = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨hJs, hu, hl, hes⟩
    have huy : HeapUpd W h (s.heap ++ [.arr [ys[i], .int i]]) := hu.trans (HeapUpd.append _ _ _)
    have hRy : ewiR ys s.heap.length i (s.heap ++ [.arr [ys[i], .int i]]) (.ref "Array" s.heap.length) :=
      ⟨s.heap.length, rfl, Nat.le_refl _, hi, by simp [arrGet]⟩
    rcases hy i hi s ((P0.set enumX ys[i]).set enumY (.int i)) _ _ hJs (HeapUpd.append _ _ _)
        (huy.mono fun _ h => .inl h) hRy with
      ⟨v, s1, hy1, he1, hu1, hJ1⟩ | ⟨d, w, s1, hy1, -, hB, hQ⟩ | ⟨cl, m, rv, s1, hy1, hX, hQ⟩
    · left
      refine ⟨v, _, ewiBlk_ok hes hmk hy1, hJe _ _ _ hJ1, huy.trans hu1,
        Nat.le_trans hl (Nat.le_trans (by simp) hu1.1), ?_⟩
      show restoreVars P0 [enumX, enumY] s1.env = P0
      rw [he1]; simp [P0, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      exact ⟨_, _, ewiBlk_brkOut hes hmk hy1, fun E => by simpa using hQ E, .inl ⟨d, w, rfl, fun hb => huy.trans (hB hb)⟩⟩
    · right
      exact ⟨_, _, ewiBlk_exc hes hmk hy1, fun E => by simpa using hQ E, .inr ⟨cl, m, rv, rfl, fun hx => huy.trans (hX hx)⟩⟩
  rcases blockLoop_idx_stops I Q' hnx' hstep c.fuel 0 { env := P0, out := st.out, heap := st.heap, frames := st.frames }
      (by omega) (by omega) (show I 0 _ from ⟨hJe 0 st P0 hJ0, hst, hlo, rfl⟩) with
    ⟨ws, s', hl, hJ', hu', -⟩ | ⟨e, s', hl, hQ, ⟨d, w, rfl, hB⟩ | ⟨cl, m, rv, rfl, hX⟩⟩
  · refine ⟨.ok rv, { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hu', hJe _ _ _ hJ'⟩⟩
    simp only [P0] at hl; simp only [eachIdxO, hl]; rfl
  · refine ⟨_, s', ?_, .inr ⟨_, rfl, by simpa using hQ s'.env, ⟨fun hb _ _ _ => hB hb, fun _ _ _ _ he => (by cases he)⟩⟩⟩
    simp only [P0] at hl; simp only [eachIdxO, hl]; rfl
  · refine ⟨_, s', ?_, .inr ⟨_, rfl, by simpa using hQ s'.env, ⟨fun _ _ _ he => (by cases he), fun hx _ _ _ _ => hX hx⟩⟩⟩
    simp only [P0] at hl; simp only [eachIdxO, hl]; rfl

/-- **配列の `each_with_index` の Enumerator の `%each_pack`（`ChunkStopsETXM` の形）**: `arr_ewi_pack_stopsE` の `ChunkStopsETXM` 版。 -/
theorem arr_ewi_pack_stopsETXM {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b lo : Nat} {g : Value} {ys : List Value}
    {c : Ctx} {h : Heap} (hms : EnumrFree ms) (haW : ¬ W a) (hbW : ¬ W b)
    (hO : EnumObj h a (.ref "Array" b) (.sym "each_with_index") g) (hb : arrGet h b = some ys)
    (hfuel : ys.length < c.fuel) :
    ChunkStopsETXM B X W (fun _ => False) (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun s => lo ≤ s.heap.length) h ys.length
      (fun i M H v => ewiR ys M i H v) :=
  ewi_pack_stopsETXM (nxt := arrNext b) hms haW hO
    (fun call blk c' s => sendBlock_array call b _ [] blk c' s) (fun _ _ => rfl)
    (fun i s hu => by simp [arrNext, hu.arrGet hbW hb]) hfuel

/-- **Range の `each_with_index` の Enumerator の `%each_pack`（`ChunkStopsETXM` の形）**: `range_ewi_pack_stopsE` の
`ChunkStopsETXM` 版。 -/
theorem range_ewi_pack_stopsETXM {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a p : Nat} {g : Value} {lo up : Int} {x : Bool}
    {c : Ctx} {h : Heap} (hms : EnumrFree ms) (haW : ¬ W a)
    (hO : EnumObj h a (.range lo up x) (.sym "each_with_index") g) (hfuel : rangeLen lo up x < c.fuel) :
    ChunkStopsETXM B X W (fun _ => False) (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun s => p ≤ s.heap.length) h (rangeVals lo up x).length
      (fun i M H v => ewiR (rangeVals lo up x) M i H v) :=
  ewi_pack_stopsETXM (nxt := rangeNext lo up x) hms haW hO
    (fun call blk c' s => sendBlock_range call lo up x _ [] blk) (fun _ _ => rfl) (fun i s _ => rangeNext_eq lo up x i s)
    (by simpa using hfuel)

/-- `ewiR ys M` は、ヒープの `M` より前の番地だけの書き換えで崩れない（渡す配列は `M` 以上）。 -/
theorem ewiR_stabM {ys : List Value} {M i : Nat} {H H' : Heap} {v : Value} {Xw : Nat → Prop}
    (hr : ewiR ys M i H v) (hu : HeapUpd Xw H H') (hX : ∀ p, p < H.length → Xw p → p < M) : ewiR ys M i H' v := by
  obtain ⟨q, rfl, hq, hi, hg⟩ := hr
  exact ⟨q, rfl, hq, hi, hu.arrGet (fun hx => by have := hX q (arrGet_lt hg) hx; omega) hg⟩

/-- 番地 `a` の Enumerator が、呼び出しのヒープ `h` の中にある。 -/
theorem EnumObj.lt {h : Heap} {a : Nat} {rv m g : Value} (hO : EnumObj h a rv m g) : a < h.length := by
  obtain ⟨_, hf, -⟩ := hO; exact fieldsGet_lt hf

/-- **`xs.each_with_index.each_slice(n)` の Enumerator の `%each_pack`**: `hash_ewi_slice_chunkStopsETX` の受け手が配列の形。
番地 `b` の Enumerator が番地 `ba` の配列 `ys` の `each_with_index` を覚え、番地 `a` の Enumerator が `b` の `each_slice(n)`
（`0 < n < 2^62`）を覚えていれば、`a` の `%each_pack` は、`[x, 番号]` を `n` 個ずつに区切った、呼び出しより後ろの新しい配列を順に渡す
（`heldSliceR`。`j` 番目の区切りの `t` 番目の値は `ewiR ys M (j * n + t)`）。利用者のブロックは、
Enumerator と配列のほかの番地 `W` を書き換えてよい（呼び出しより後ろの番地を入れてもよい。渡した区切りの配列とその中の配列も書き換えてよい）。 -/
theorem arr_ewi_slice_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b ba n : Nat}
    {fs : List (String × Value)} {ys : List Value} {g : Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms2 : NoDef ms "Enumerator#each_slice&")
    (haW : ¬ W a) (hbW : ¬ W b) (hyW : ¬ W ba)
    (hO : EnumObj h b (.ref "Array" ba) (.sym "each_with_index") g) (hya : arrGet h ba = some ys)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : ys.length < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ChunkStopsETX B X W (fun _ => False) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) h (sliceLen ys.length n)
      (heldSliceR (fun i M H v => ewiR ys M i H v) ys.length n h.length) :=
  enumr_slice_enumr_chunkStopsETX (hms "Enumerator#%each_pack&" (by decide)) haW hf hrecv hmeth harg
    (enumr_each_slice_stopsETXM hms2 hn hn' (fun _ hj => hj.elim)
      (fun _ _ _ _ _ _ hr hu hX => ewiR_stabM hr hu hX)
      (arr_ewi_pack_stopsETXM (k := k) hms (fun hx => hx.elim hbW (fun h => by have := hO.lt; omega))
        (fun hx => hx.elim hyW (fun h => by have := arrGet_lt hya; omega)) hO hya hfuel))

/-- **`xs.each_with_index.each_cons(n)` の Enumerator の `%each_pack`**: `arr_ewi_slice_chunkStopsETX` の `each_cons` 版。
`a` の `%each_pack` は、`[x, 番号]` の長さ `n` の窓を、呼び出しより後ろの新しい配列にして順に渡す（`heldConsR`。`j` 番目の窓の
`t` 番目の値は `ewiR ys M (j + t)`）。 -/
theorem arr_ewi_cons_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b ba n : Nat}
    {fs : List (String × Value)} {ys : List Value} {g : Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms2 : NoDef ms "Enumerator#each_cons&") (hWt : ∀ j, W j → j < h.length)
    (haW : ¬ W a) (hbW : ¬ W b) (hyW : ¬ W ba)
    (hO : EnumObj h b (.ref "Array" ba) (.sym "each_with_index") g) (hya : arrGet h ba = some ys)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : ys.length < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ChunkStopsETX B X W (fun _ => False) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) h (ys.length + 1 - n)
      (heldConsR (fun i M H v => ewiR ys M i H v) n h.length) :=
  enumr_cons_enumr_chunkStopsETX (hms "Enumerator#%each_pack&" (by decide)) haW hf hrecv hmeth harg
    (enumr_each_cons_stopsETXM hms2 hn hn' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hfuel) hWt (fun _ hj => hj.elim)
      (fun _ _ _ _ _ _ hr hu hX => ewiR_stabM hr hu hX)
      (arr_ewi_pack_stopsETXM (k := k) hms (fun hx => hx.elim hbW (fun h => by have := hO.lt; omega))
        (fun hx => hx.elim hyW (fun h => by have := arrGet_lt hya; omega)) hO hya hfuel))

/-- **`(lo..up).each_with_index.each_slice(n)` の Enumerator の `%each_pack`**: `arr_ewi_slice_chunkStopsETX` の受け手が Range の形
（ブロックが書き換えてよい番地も同じ）。 -/
theorem range_ewi_slice_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b n : Nat}
    {fs : List (String × Value)} {lo up : Int} {x : Bool} {g : Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms2 : NoDef ms "Enumerator#each_slice&")
    (haW : ¬ W a) (hbW : ¬ W b)
    (hO : EnumObj h b (.range lo up x) (.sym "each_with_index") g)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : rangeLen lo up x < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ChunkStopsETX B X W (fun _ => False) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) h (sliceLen (rangeVals lo up x).length n)
      (heldSliceR (fun i M H v => ewiR (rangeVals lo up x) M i H v) (rangeVals lo up x).length n h.length) :=
  enumr_slice_enumr_chunkStopsETX (hms "Enumerator#%each_pack&" (by decide)) haW hf hrecv hmeth harg
    (enumr_each_slice_stopsETXM hms2 hn hn' (fun _ hj => hj.elim)
      (fun _ _ _ _ _ _ hr hu hX => ewiR_stabM hr hu hX)
      (range_ewi_pack_stopsETXM (k := k) hms (fun hx => hx.elim hbW (fun h => by have := hO.lt; omega)) hO hfuel))

/-- **`(lo..up).each_with_index.each_cons(n)` の Enumerator の `%each_pack`**: `arr_ewi_cons_chunkStopsETX` の受け手が Range の形。 -/
theorem range_ewi_cons_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b n : Nat}
    {fs : List (String × Value)} {lo up : Int} {x : Bool} {g : Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms2 : NoDef ms "Enumerator#each_cons&") (hWt : ∀ j, W j → j < h.length)
    (haW : ¬ W a) (hbW : ¬ W b)
    (hO : EnumObj h b (.range lo up x) (.sym "each_with_index") g)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : rangeLen lo up x < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ChunkStopsETX B X W (fun _ => False) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) h ((rangeVals lo up x).length + 1 - n)
      (heldConsR (fun i M H v => ewiR (rangeVals lo up x) M i H v) n h.length) :=
  enumr_cons_enumr_chunkStopsETX (hms "Enumerator#%each_pack&" (by decide)) haW hf hrecv hmeth harg
    (enumr_each_cons_stopsETXM hms2 hn hn'
      (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by simpa using hfuel)) hWt (fun _ hj => hj.elim)
      (fun _ _ _ _ _ _ hr hu hX => ewiR_stabM hr hu hX)
      (range_ewi_pack_stopsETXM (k := k) hms (fun hx => hx.elim hbW (fun h => by have := hO.lt; omega)) hO hfuel))

/-- **区切りの `t` 番目の `[x, 番号]`**: `arr_ewi_slice_chunkStopsETX` が渡す `j` 番目の区切り `v` は番地 `L` 以上の配列 `q` で、
その `t` 番目（`t` は区切りの長さより前）は番地 `L` 以上の配列 `p` の `[ys[j * n + t], j * n + t]`。 -/
theorem heldArrEwi_at {ys : List Value} {N n L j : Nat} {H : Heap} {v : Value}
    (hr : heldSliceR (fun i M H v => ewiR ys M i H v) N n L j H v) {t : Nat} (ht : t < min n (N - j * n)) :
    ∃ q ps p, v = .ref "Array" q ∧ L ≤ q ∧ arrGet H q = some ps ∧ arrIndex ps t = .ref "Array" p ∧ L ≤ p ∧
      ∃ hjt : j * n + t < ys.length, arrGet H p = some [ys[j * n + t], .int ((j * n + t : Nat) : Int)] := by
  obtain ⟨q, ps, hv, hq, hg, hl, hp⟩ := hr
  have htl : t < ps.length := by rw [hl]; exact ht
  obtain ⟨M, hLM, p, hv', hpM, hjt, hg1⟩ := hp t htl
  exact ⟨q, ps, p, hv, hq, hg, by rw [arrIndex_of_lt ps htl]; exact hv', by omega, hjt, hg1⟩

/-- **窓の `t` 番目の `[x, 番号]`**: `arr_ewi_cons_chunkStopsETX` が渡す `j` 番目の窓 `v` は番地 `L` 以上の配列 `q` で、
その `t` 番目（`t < n`）は番地 `L` 以上の配列 `p` の `[ys[j + t], j + t]`。 -/
theorem heldArrEwiC_at {ys : List Value} {n L j : Nat} {H : Heap} {v : Value}
    (hr : heldConsR (fun i M H v => ewiR ys M i H v) n L j H v) {t : Nat} (ht : t < n) :
    ∃ q ps p, v = .ref "Array" q ∧ L ≤ q ∧ arrGet H q = some ps ∧ arrIndex ps t = .ref "Array" p ∧ L ≤ p ∧
      ∃ hjt : j + t < ys.length, arrGet H p = some [ys[j + t], .int ((j + t : Nat) : Int)] := by
  obtain ⟨q, ps, hv, hq, hg, hl, hp⟩ := hr
  have htl : t < ps.length := by rw [hl]; exact ht
  obtain ⟨M, hLM, p, hv', hpM, hjt, hg1⟩ := hp t htl
  exact ⟨q, ps, p, hv, hq, hg, by rw [arrIndex_of_lt ps htl]; exact hv', by omega, hjt, hg1⟩

end SpinelSem
