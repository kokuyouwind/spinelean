import SpinelSem.EnumrCallLemmas
import SpinelSem.EnumrRevNextLemmas
import SpinelSem.EwiEnumLemmas

/-!
# ブロックなしの `each_with_index` の Enumerator を `reverse_each` で包んで回す

docs/decisions/2026-12-08-ewi-reverse-each.md。`xs.each_with_index.reverse_each { |x, i| ... }` の形。`reverse_each` は中の
Enumerator の `%each_pack` が渡す値を配列 `%r` に集めてから後ろから渡す。`each_with_index` の Enumerator の `%each_pack` は値を
渡すたびに新しい組の配列 `[x, i]` をヒープに置くので、`with_index(o)` と同じく、集めた値はヒープの関係として言う
（`enumr_reverse_each_stopsGH`）。

- `ewi_pack_stopsE`: **`each_with_index` の Enumerator の `%each_pack` の一般の仕様**（書き換えてよい番地と例外を許した形）。
  受け手の `each_with_index` が `i` 回目に値の列 `ys` の `i` 番目を読むなら、`i` 番目に組の配列 `[ys[i], i]` を渡す（`ewiR`）。
  `arr_ewi_packSeqR`（ヒープを書き換えない形）の、`ChunkStopsE` で言い直したもの
- `ewiR_stab`: 番地 `lo` より前しか書き換えないなら、`ewiR` は崩れない
- `ewi_reverse_each_stopsE`: `each_with_index` の Enumerator を `reverse_each { ... }` で回すと、`i` 回目に組
  `[ys[n - 1 - i], n - 1 - i]` を渡す。ブロックは成功して進むか、`break` か例外で抜けてよい
- `arr_ewi_reverse_each_stopsE`・`range_ewi_reverse_each_stopsE`: 受け手が配列・Range の場合
-/

namespace SpinelSem

/-- `ewiBlk` の1回（ブロックが例外で抜ける形）。 -/
theorem ewiBlk_exc {ms : Methods} {k : Nat} {c : Ctx} {y : Blk} {x : Value} {i : Nat} {cl m : String} {rv : Value}
    {s s1 : St} {P : Env} (hes : s.env = P) (hmk : List.lookup blockMarker P = some (.bool true))
    (hy : y [.ref "Array" s.heap.length]
      { s with env := (P.set enumX x).set enumY (.int i), heap := s.heap ++ [.arr [x, .int i]] } = (.error (.exc cl m rv), s1)) :
    ewiBlk ms k c y [x, .int i] s = (.error (.exc cl m rv), { s1 with env := restoreVars P [enumX, enumY] s1.env }) := by
  rw [ewiBlk_pre hes hmk, hy]; rfl

/-- **`each_with_index` の Enumerator の `%each_pack` の一般の仕様（書き換えてよい番地と例外を許した形）**: 番地 `a` の
Enumerator が受け手 `rv` の `each_with_index` を覚えていて（ブロックは `a` を書き換えない）、`rv` のブロックつきの
`each_with_index` が `i` 回目に（`W` の外のヒープから）値の列 `ys` の `i` 番目を読むなら、ヒープの長さが `lo` 以上の状態から
呼んだ `%each_pack` は、`i` 番目に新しい組の配列 `[ys[i], i]`（番地 `lo` 以上）を渡す。ブロックは成功して進むか、`break` か
例外で抜けてよい。 -/
theorem ewi_pack_stopsE {W : Nat → Prop} {ms : Methods} {k a lo : Nat} {rv g : Value} {ys : List Value} {c : Ctx} {h : Heap}
    {nxt : Nat → St → Option Value}
    (hms : EnumrFree ms) (haW : ¬ W a) (hO : EnumObj h a rv (.sym "each_with_index") g)
    (hsb : ∀ (call : Callee) (blk : Block) (c' : Ctx) (s : St), sendBlock call rv "each_with_index" [] blk c' s =
      blockSendO c'.mode (fun ws s => blk.run ws c' s) c'.fuel rv "each_with_index" [] s)
    (hidx : ∀ (blk : List Value → St → Outcome Value) (s : St),
      blockSendO c.mode blk c.fuel rv "each_with_index" [] s = eachIdxO blk nxt c.fuel rv s)
    (hnx : ∀ i s, HeapUpd W h s.heap → nxt i s = ys[i]?) (hfuel : ys.length < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => lo ≤ s.heap.length) h ys.length (ewiR ys lo) := by
  intro y st J Q hlo hst hJ hJh h0 hy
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
  let Q' : Error → St → Prop := fun e s =>
    (∃ d w, e = .brkOut d w ∧ ∀ E : Env, Q e { s with env := E }) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E })
  have hmk : List.lookup blockMarker P0 = some (.bool true) := rfl
  have hnx' : ∀ i s, I i s → nxt i s = ys[i]? := fun i s ⟨_, hu, _⟩ => hnx i s hu
  have hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', ewiBlk ms k c y [ys[i], .int i] s = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ e s', ewiBlk ms k c y [ys[i], .int i] s = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨hJs, hu, hl, hes⟩
    let Sy : St := { s with env := (P0.set enumX ys[i]).set enumY (.int i), heap := s.heap ++ [.arr [ys[i], .int i]] }
    have hJy : J i Sy := hJ i _ _ (hJh i s _ hJs)
    have huy : HeapUpd W h Sy.heap := hu.trans (HeapUpd.append _ _ _)
    have hRy : ewiR ys lo i Sy.heap (.ref "Array" s.heap.length) :=
      ⟨s.heap.length, rfl, hl, hi, by simp [Sy, arrGet]⟩
    rcases hy i hi Sy _ hJy huy hRy with
      ⟨v, s1, hy1, he1, hu1, hJ1⟩ | ⟨d, w, s1, hy1, -, hQ⟩ | ⟨cl, m, rv, s1, hy1, hQ⟩
    · left
      refine ⟨v, _, ewiBlk_ok hes hmk hy1, hJ _ _ _ hJ1, huy.trans hu1,
        Nat.le_trans hl (Nat.le_trans (by simp [Sy]) hu1.1), ?_⟩
      show restoreVars P0 [enumX, enumY] s1.env = P0
      rw [he1]; simp [P0, Sy, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      exact ⟨_, _, ewiBlk_brkOut hes hmk hy1, .inl ⟨d, w, rfl, fun E => by simpa using hQ E⟩⟩
    · right
      exact ⟨_, _, ewiBlk_exc hes hmk hy1, .inr ⟨cl, m, rv, rfl, fun E => by simpa using hQ E⟩⟩
  rcases blockLoop_idx_stops I Q' hnx' hstep c.fuel 0 { env := P0, out := st.out, heap := st.heap, frames := st.frames }
      (by omega) (by omega) (show I 0 _ from ⟨hJ 0 st P0 h0, hst, hlo, rfl⟩) with
    ⟨ws, s', hl, hJ', hu', -⟩ | ⟨e, s', hl, hQ'⟩
  · refine ⟨.ok rv, { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hu', hJ _ _ _ hJ'⟩⟩
    simp only [P0] at hl; simp only [eachIdxO, hl]; rfl
  · rcases hQ' with ⟨d, w, rfl, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
    · refine ⟨_, s', ?_, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩
      simp only [P0] at hl; simp only [eachIdxO, hl]; rfl
    · refine ⟨_, s', ?_, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩
      simp only [P0] at hl; simp only [eachIdxO, hl]; rfl

/-- 番地 `lo` より前しか書き換えないなら、`ewiR` は崩れない。 -/
theorem ewiR_stab {ys : List Value} {lo i : Nat} {H H' : Heap} {v : Value} {V : Nat → Prop}
    (hV : ∀ j, V j → j < lo) (hr : ewiR ys lo i H v) (hu : HeapUpd V H H') : ewiR ys lo i H' v := by
  obtain ⟨q, rfl, hq, hi, hg⟩ := hr
  exact ⟨q, rfl, hq, hi, hu.arrGet (fun hv => by have := hV q hv; omega) hg⟩

/-- **`each_with_index` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形）**: 番地 `a` の Enumerator が受け手
`rv` の `each_with_index` を覚えていて、`rv` のブロックつきの `each_with_index` が `i` 回目に値の列 `ys` の `i` 番目を読むなら
（ヒープの番地 `W` と `L` を書き換えても変わらない）、ヒープの長さが `L` の状態から呼んだ `a` の `reverse_each { ... }` は、
`i` 回目に組 `[ys[n - 1 - i], n - 1 - i]`（`n` は `ys` の長さ。番地 `L + 1` 以上の配列）を渡す。ブロックは成功して進むか、
`break` か例外で抜けてよい。ブロックが書き換えてよい番地 `W` は、呼び出しより後ろで `L` より前にあること。 -/
theorem ewi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a L : Nat} {rv g : Value} {ys : List Value} {c : Ctx}
    {h : Heap} {nxt : Nat → St → Option Value}
    (hms : EnumrFree ms) (hrev : NoDef ms "Enumerator#reverse_each&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hO : EnumObj h a rv (.sym "each_with_index") g)
    (hsb : ∀ (call : Callee) (blk : Block) (c' : Ctx) (s : St), sendBlock call rv "each_with_index" [] blk c' s =
      blockSendO c'.mode (fun ws s => blk.run ws c' s) c'.fuel rv "each_with_index" [] s)
    (hidx : ∀ (blk : List Value → St → Outcome Value) (s : St),
      blockSendO c.mode blk c.fuel rv "each_with_index" [] s = eachIdxO blk nxt c.fuel rv s)
    (hnx : ∀ i s, HeapUpd (fun j => W j ∨ j = L) h s.heap → nxt i s = ys[i]?) (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h ys.length (revR ys.length (ewiR ys (L + 1))) := by
  let Win : Nat → Prop := fun j => W j ∨ j = L
  have hWin : ∀ j, Win j → j ≤ L := fun j hj => hj.elim (fun hw => Nat.le_of_lt (hW j hw).2) Nat.le_of_eq
  have haW : ¬ Win a := by
    obtain ⟨fs, hf, -⟩ := hO
    have := fieldsGet_lt hf
    exact fun hw => hw.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)
  have hin : ChunkStopsW Win
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L + 1) h ys.length (ewiR ys (L + 1)) := by
    refine chunkStopsW_of_chunkStopsE fun y st J Q hP => ?_
    exact ewi_pack_stopsE (lo := L + 1) hms haW hO hsb hidx hnx hfuel y st J Q (Nat.le_of_eq hP.symm)
  have := enumr_reverse_each_stopsGH (W := W) (Win := Win) (Rout := ewiR ys (L + 1)) (M := 0) (k := k) (L := L)
    hrev hfuel hmode (fun hw => by have := (hW L hw).2; omega)
    (fun j hj => hj.elim .inl (fun h => .inr (h ▸ hL))) (fun _ h => .inl h) (.inr rfl)
    (fun _ _ _ h => h) (fun _ _ _ _ h hu => ewiR_stab (fun j hj => Nat.lt_succ_of_le (hWin j hj)) h hu)
    (fun _ _ _ _ => Nat.zero_le _) hin
  exact chunkStopsE_weakenR (fun _ _ _ h => h.1) this

/-- **配列の `each_with_index` の Enumerator を `reverse_each { ... }` で回す**: 番地 `a` の Enumerator が番地 `b` の配列 `ys` の
`each_with_index` を覚えていれば、`xs.each_with_index.reverse_each { |x, i| ... }` は `i` 回目に組 `[ys[n - 1 - i], n - 1 - i]`
を渡す。ブロックは配列 `b` を書き換えない（`W` は呼び出しより後ろ）。 -/
theorem arr_ewi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b L : Nat} {g : Value} {ys : List Value} {c : Ctx}
    {h : Heap} (hms : EnumrFree ms) (hrev : NoDef ms "Enumerator#reverse_each&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L)
    (hO : EnumObj h a (.ref "Array" b) (.sym "each_with_index") g) (hb : arrGet h b = some ys)
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h ys.length (revR ys.length (ewiR ys (L + 1))) := by
  have hbl := arrGet_lt hb
  exact ewi_reverse_each_stopsE (nxt := arrNext b) hms hrev hW hL hO
    (fun call blk c' s => sendBlock_array call b _ [] blk c' s) (fun _ _ => rfl)
    (fun i s hu => by
      simp [arrNext, hu.arrGet (fun hw => hw.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)) hb])
    hfuel hmode

/-- **Range の `each_with_index` の Enumerator を `reverse_each { ... }` で回す**: 番地 `a` の Enumerator が Range `lo..up`
（`x` なら `lo...up`）の `each_with_index` を覚えていれば、`(lo..up).each_with_index.reverse_each { |x, i| ... }` は、
後ろから組 `[lo + j, j]` を渡す。 -/
theorem range_ewi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a L : Nat} {g : Value} {lo up : Int} {x : Bool}
    {c : Ctx} {h : Heap} (hms : EnumrFree ms) (hrev : NoDef ms "Enumerator#reverse_each&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L)
    (hO : EnumObj h a (.range lo up x) (.sym "each_with_index") g)
    (hfuel : rangeLen lo up x < c.fuel) (hmode : c.mode = .cruby ∨ rangeLen lo up x < 9223372036854775807) :
    ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h (rangeVals lo up x).length
      (revR (rangeVals lo up x).length (ewiR (rangeVals lo up x) (L + 1))) :=
  ewi_reverse_each_stopsE (nxt := rangeNext lo up x) hms hrev hW hL hO
    (fun call blk c' s => sendBlock_range call lo up x _ [] blk) (fun _ _ => rfl) (fun i s _ => rangeNext_eq lo up x i s)
    (by simpa using hfuel) (by simpa using hmode)

end SpinelSem
