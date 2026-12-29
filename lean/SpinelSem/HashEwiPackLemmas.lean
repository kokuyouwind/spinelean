import SpinelSem.EnumrCallLemmas
import SpinelSem.HashSliceConsWiRevLemmas
import SpinelSem.TmpWriteFreshProtocol

/-!
# Hash の `each_with_index` の Enumerator（回しているあいだだけ書き換える番地つきの約束）

docs/decisions/2026-12-11-hash-ewi-ewo-find-pairs.md。ブロックなしの `h.each_with_index` は、Hash と `each_with_index` を覚えた
Enumerator になる。その `%each_pack` は Hash の `each_with_index` に、受けた2つの値を組の配列 `[x, i]` にまとめて `yield` する
ブロックを渡す。Hash の `each_with_index` は Enumerable の本体で、番号 `%i` を 0 から数え、`self.each` が `self.%each_assoc` に
なっている。`HashEwoLemmas.lean` の `each_with_object` と同じ形で、memo の代わりに番号を渡す。

- `hashEwiR`: `i` 回目の値は、番地 `L0` 以上の新しい配列 `[組の配列, i]` で、組の配列も番地 `L0` 以上、中身は `i` 番目の組 `[k, v]`
- `hash_each_with_index_enumr`: ブロックなしの `h.each_with_index` が作る Enumerator
- `hash_ewi_pack_stopsETXIM`: その Enumerator の `%each_pack`（`break`・例外で抜けてよく、抜けたあとも Hash の番地が戻る。値を渡すとき
  Hash の組と既定値が変わっておらず、動いている `each` の数が 0 でない。渡す2つの配列はその回の始まりより後ろにある（`ChunkStopsETXM`））。
  `hash_ewi_pack_stopsETXI` はその系（`hashEwiR_le`）、`hash_ewi_pack_stopsETX` はさらにその系
- `hash_wi_chunkStopsETX`: `h.each.with_index(off)` の Enumerator の `%each_pack`（`break`・例外のあとも Hash の番地が戻る形）
-/

namespace SpinelSem

/-- **`[組の配列, 番号]` の関係**: `i` 回目の値 `v` は番地 `L0` 以上の配列 `[.ref "Array" q, i]` で、`q` も番地 `L0` 以上、
その中身は `es` の `i` 番目の組 `[k, v]`。 -/
def hashEwiR (es : List (Value × Value)) (L0 : Nat) : Nat → Heap → Value → Prop :=
  fun i H v => ∃ p q kv, es[i]? = some kv ∧ v = .ref "Array" p ∧ L0 ≤ p ∧ L0 ≤ q ∧
    arrGet H p = some [.ref "Array" q, .int i] ∧ arrGet H q = some [kv.1, kv.2]

/-- Hash の `each_with_index` の本体（Enumerable の本体の `each` を `%each_assoc` にしたもの）。 -/
def hashEwiBody : Expr :=
  .ite .blockGiven
    (.seq (.assign enumI (.int 0)) (.seq (.sendBlock .self "%each_assoc" [] [enumX] [enumX, enumY, cmpVar]
      (.seq (.yield [.var enumX, .var enumI]) (.assign enumI (.binop .add (.var enumI) (.int 1))))) .self))
    (enumrNewE "each_with_index" .nil)

theorem builtinEnumTarget_hashEwi :
    builtinEnumTarget? "Hash#each_with_index" = some (enumMethod "Hash" "each_with_index" [] [] hashEwiBody, false) := by
  kernel_rfl

/-- **ブロックなしの `h.each_with_index`** は、ヒープの末尾に、Hash の `each_with_index` を覚えた Enumerator を作る（引数 nil・位置 0）。 -/
theorem hash_each_with_index_enumr {ms : Methods} {k a : Nat} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Hash#each_with_index") :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Hash" a) "each_with_index" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      EnumSt (st.heap ++ [.fields fs]) st.heap.length (.ref "Hash" a) (.sym "each_with_index") .nil 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hfb : enumFallback "Hash" "each_with_index" false = true := by decide
  simp [dispatch, dispatchO, hfb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_hashEwi, invokeBuiltinO, invokeDefO,
    enumMethod]
  have hpr : hashEwiBody.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [hashEwiBody, enumrNewE, denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey,
    denoteArgs_cons, denoteArgs_nil, newObj, ctorName, methodKey, symLit]
  simp only [table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨_, fieldsGet_append_self _ _, ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, Value.truthy]

theorem builtinEnumTarget_hashEwiB :
    builtinEnumTarget? "Hash#each_with_index&" = some (enumMethod "Hash" "each_with_index" [] [] hashEwiBody, true) := by
  kernel_rfl

/-- **Hash の `each_with_index` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が番地 `a` の Hash（組の列 `es`）の
`each_with_index` を覚えていれば、ヒープの長さが `L0` 以上の状態から呼んだ `%each_pack` は、`i` 回目に、ヒープの末尾に作った新しい
配列 `[組の配列, i]` を渡す。組の配列も直前に作った新しい配列 `[k, v]`（`es` の `i` 番目の組）で、どちらも番地 `L0` 以上（`hashEwiR`）。
回しているあいだだけ Hash の番地 `a` を書き換え（動いている `each` の数）、終わったら（`break`・例外で抜けても）戻す。ブロックは成功して
進むか、`break` か例外で抜けてよい。ブロックは Enumerator `b` と Hash `a` のほかの番地 `W` を書き換えてよい。`B`（`X`）が成り立ち、
ブロックが `break`（例外）で抜けるときも `W` だけを書き換えるなら、`break`（例外）で止まったときのヒープも `h` から `W` だけを
書き換えたもの。値を渡すときの Hash は組と既定値が変わっておらず、動いている `each` の数が 0 でない（`HashIterAt`）。
渡す2つの配列は、その回の始まりのヒープより後ろにある（`ChunkStopsETXM`。docs/decisions/2026-12-12-hash-ewi-slice-cons.md）。番号 `i`（`es` の長さまで）が整数のモードに収まること。 -/
theorem hash_ewi_pack_stopsETXIM {B X : Prop} {W : Nat → Prop} {ms : Methods} {k b a L0 : Nat}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_with_index&") (hbW : ¬ W b) (haW : ¬ W a)
    (hO : EnumObj h b (.ref "Hash" a) (.sym "each_with_index") .nil)
    (hh : hashGet h a = some (es, d, m)) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode j) :
    ChunkStopsETXM B X W (· = a) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun s => L0 ≤ s.heap.length) h es.length
      (fun i M H v => (hashEwiR es M i H v ∧ L0 ≤ M) ∧ HashIterAt H a es d True) := by
  intro y st J Q hL0 hst hJe hJT hQT hJ0 hy
  obtain ⟨fs, hf, hrecv, hmeth, harg⟩ := hO
  have hf' := hst.fieldsGet hbW hf
  have hha : st.heap[a]? = some (.hash es d m) := hst.getElem? haW (heap_of_hashGet hh)
  obtain ⟨h1, h2, h3⟩ := hms0
  dsimp only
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
    denote_enumrCallE_each_with_index _ rfl hf' hrecv (by decide)]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_hash_enum _ _ (by decide)]
  obtain ⟨h4, h5, h6⟩ := hms1
  generalize hYB : yieldBlkO _ _ _ = YB
  simp only [callBlockO]
  rw [table_succ]
  simp only [blockName, methodKey] at h4 h5 h6 ⊢
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_hashEwiB]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [selfKey, blockMarker, rubym, Methods.find?, withHomeO, catchRetO]
  have hpr2 : hashEwiBody.hasProcRet = false := by decide
  simp only [hpr2]
  simp [hashEwiBody, denote, rubym, blockGivenM, blockMarker, List.lookup, selfKey, selfVal, evalSelf, liftE, Env.set, enumI,
    denoteArgs_nil, bindO_ok]
  rw [sendBlock_hash]
  let Ei : Nat → Env := fun i => [("%i", Value.int i), ("%block", Value.bool true), ("self", Value.ref "Hash" a)]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" b)]
  let ctx : Ctx := { mode := c.mode, fuel := c.fuel, blk := some YB }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM [enumX] [enumX, enumY, cmpVar] (do
      let x ← denoteArgs (table ms (k + 2)) [Expr.var enumX, Expr.var "%i"]
      let _ ← yieldM x
      let x ← var "%i"
      let x_1 ← lit 1
      let __do_lift ← binop BinOp.add x x_1
      assign "%i" __do_lift)).run ws ctx s
  let I : Nat → St → Prop := fun i s => s.env = Ei i ∧ (∃ F, s.frames = P0 :: F ∧ J i { s with frames := F }) ∧
    HeapUpd (fun j => W j ∨ j = a) h s.heap ∧ hashGet s.heap a = some (es, d, m + 1) ∧ L0 ≤ s.heap.length
  let Q' : Error → St → Prop := fun e s =>
    (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∧
      (B → HeapUpd (fun j => W j ∨ j = a) h s.heap ∧ hashGet s.heap a = some (es, d, m + 1)) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∧
      (X → HeapUpd (fun j => W j ∨ j = a) h s.heap ∧ hashGet s.heap a = some (es, d, m + 1))
  have hstep : ∀ i (hi : i < es.length) s, I i s →
      (∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
        Q' e s') := by
    intro i hi s ⟨hes, ⟨F, hF, hJs⟩, hhs, hhg, hls⟩
    let p1 : Nat := s.heap.length
    let s1 : St := { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] }
    have hmk : List.lookup blockMarker ((Ei i).set enumX (.ref "Array" p1)) = some (.bool true) := by
      simp [Ei, Env.set, List.lookup, blockMarker, enumX]
    simp only [blk, Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
      bindParams, List.headD_cons, RubyM.bind_run, hes]
    simp [denoteArgs_cons, denoteArgs_nil, denote, rubym, var, Env.lookup_set_self, yieldM, yieldO, ctx]
    have hla : ((Ei i).set enumX (Value.ref "Array" (List.length s.heap))).lookup "%i" = .int i := by
      simp [Ei, Env.set, Env.lookup, List.lookup, enumX]
    rw [hla, hmk]
    subst hYB
    simp only [yieldBlkO, hF]
    simp [blockM, yieldArgs, bindParams, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, arrLit, allocO, yieldM, yieldO, P0,
      Env.set, List.lookup, blockMarker, enumX, enumY]
    let Sy : St := St.mk [("%y", Value.int i), ("%x", Value.ref "Array" s.heap.length), ("%block", Value.bool true),
        ("self", Value.ref "Enumerator" b)] s.out
      (s.heap ++ [.arr [es[i].1, es[i].2], .arr [.ref "Array" s.heap.length, .int i]]) F
    have huy : HeapUpd (fun j => W j ∨ j = a) h Sy.heap := hhs.trans (HeapUpd.append _ _ _)
    have hRy : hashEwiR es s.heap.length i Sy.heap (.ref "Array" (s.heap.length + 1)) := by
      refine ⟨s.heap.length + 1, s.heap.length, es[i], List.getElem?_eq_getElem hi, rfl, by omega, Nat.le_refl _, ?_, ?_⟩
      · simp [Sy, arrGet]
      · simp [Sy, arrGet]
    have hadd : evalBinOp c.mode BinOp.add (Value.int i) (Value.int 1) = .ok (.int ((i + 1 : Nat) : Int)) := by
      rw [evalBinOp_add (by simpa using hfit (i + 1) (by omega))]; simp
    rcases hy i hi { s with frames := F } Sy.env Sy.heap _ hJs (HeapUpd.append _ _ _) huy
        ⟨⟨hRy, hls⟩, m + 1, hashGet_append_left hhg, fun _ => Nat.succ_ne_zero m⟩ with ⟨v', s2, hY2, he2, hu2, hJ2⟩ | ⟨d', w, s2, hY2, hd, hB, hQ⟩ |
        ⟨cl, m', rv, s2, hY2, hX, hQ⟩
    · left
      simp only [Sy] at hY2
      simp [hY2, retToO, handleO, excO]
      simp [Ei, List.filter, Env.lookup, List.lookup, liftE, hadd]
      have hre : restoreVars [("%i", Value.int ↑i), ("%block", Value.bool true), ("self", Value.ref "Hash" a)]
          ["%x", "%y", cmpVar] [("%i", Value.int (↑i + 1)), ("%x", Value.ref "Array" (List.length s.heap)),
            ("%block", Value.bool true), ("self", Value.ref "Hash" a)] = Ei (i + 1) := by
        simp [Ei, restoreVars, List.filter, List.lookup, cmpVar]
      have hrp : restoreVars P0 ["%x", "%y"] s2.env = P0 := by
        rw [he2]; simp [P0, Sy, restoreVars, List.filter, List.lookup]
      refine ⟨_, _, ⟨rfl, rfl⟩, hre, ⟨s2.frames, by simp [hrp, P0], by simpa using hJe _ _ _ hJ2⟩, huy.trans (hu2.mono fun _ h => .inl h),
        hashGet_upd hu2 haW (hashGet_append_left hhg), ?_⟩
      have := hu2.1; simp only [Sy, List.length_append] at this; show L0 ≤ s2.heap.length; simp at this; omega
    · right
      simp only [Sy] at hY2
      simp [hY2, retToO, handleO, excO]
      exact ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨d', w, rfl, hd, fun E => by simpa using hQ E⟩, fun hb =>
        ⟨huy.trans ((hB hb).mono fun _ h => .inl h), hashGet_upd (hB hb) haW (hashGet_append_left hhg)⟩⟩⟩
    · right
      simp only [Sy] at hY2
      simp [hY2, retToO, handleO, excO]
      exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨⟨cl, m', rv, rfl, fun E => by simpa using hQ E⟩, fun hx =>
        ⟨huy.trans ((hX hx).mono fun _ h => .inl h), hashGet_upd (hX hx) haW (hashGet_append_left hhg)⟩⟩⟩
  let S0 : St := { env := Ei 0, out := st.out, heap := st.heap, frames := P0 :: st.frames }
  have hS0 : hashIterSet (· + 1) a S0 = { S0 with heap := st.heap.set a (.hash es d (m + 1)) } := hashIterSet_heap hha
  have hset : HeapUpd (· = a) st.heap (st.heap.set a (.hash es d (m + 1))) := HeapUpd.set (W := fun x => x = a) rfl _
  have hI0 : I 0 (hashIterSet (· + 1) a S0) := by
    rw [hS0]
    refine ⟨rfl, ⟨st.frames, rfl, ?_⟩, (hst.mono fun _ h => .inl h).trans (hset.mono fun _ h => .inr h),
      hashGet_of_eq ?_, by simpa using hL0⟩
    · simpa using hJT 0 _ _ (hJe 0 st (Ei 0) hJ0) hset
    · have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hha).1
      simp [hlt]
  rcases each_assoc_stops (mode := c.mode) (bound := c.fuel) (blk := blk) (st := S0) I Q' (hashGet_of_eq hha)
      (fun i s hs => hs.2.2.2.1) hstep hfuel hI0 with ⟨s', e, hI'⟩ | ⟨e, s', e2, hk⟩
  · rw [show enumAssocEach = "%each_assoc" from rfl] at e
    obtain ⟨hes, ⟨F, hF, hJn⟩, hh', hg', -⟩ := hI'
    have hb1 : hashIterSet (· - 1) a s' = { s' with heap := s'.heap.set a (.hash es d m) } :=
      hashIterSet_heap (heap_of_hashGet hg')
    have hb2 : HeapUpd (· = a) s'.heap (s'.heap.set a (.hash es d m)) := HeapUpd.set (W := fun x => x = a) rfl _
    erw [e]
    rw [hb1]
    simp [hes, hF, popFrameO, Ei, List.lookup]
    refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, ?_, ?_⟩⟩
    · refine ⟨by simpa using hh'.1, fun j hj hw => ?_⟩
      by_cases hja : j = a
      · subst hja
        rw [List.getElem?_set_self (by have := hh'.1; omega)]
        exact (heap_of_hashGet hh).symm
      · rw [List.getElem?_set_ne (Ne.symm hja)]
        exact hh'.2 j hj (fun h => h.elim hw hja)
    · simpa using hJe _ _ st.env (hJT _ _ _ hJn hb2)
  · rw [show enumAssocEach = "%each_assoc" from rfl] at e2
    obtain ⟨hb2, hb1, hb3⟩ := hashIterSet_upd (f := (· - 1)) (a := a) (s := s')
    rcases hk with ⟨⟨d', w, rfl, hd, hQ⟩, hB⟩ | ⟨⟨cl, m', rv, rfl, hQ⟩, hX⟩
    · erw [e2]
      have hne : d' ≠ st.frames.length := by omega
      simp [brkResult, hne, popFrameSt]
      refine ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨_, rfl, ?_, fun hb _ _ _ => ?_, fun _ _ _ _ h => by cases h⟩⟩
      · rw [hb1]; simpa using hQT _ _ _ (hQ ((s'.frames.head?).getD [("%block", Value.bool true), ("self", Value.ref "Enumerator" b)])) hb2 hb3
      · exact hashIterSet_restore hh (hB hb).1 (hB hb).2
    · erw [e2]
      simp [brkResult, popFrameSt]
      refine ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨_, rfl, ?_, fun _ _ _ h => (by cases h), fun hx _ _ _ _ => ?_⟩⟩
      · rw [hb1]; simpa using hQT _ _ _ (hQ ((s'.frames.head?).getD [("%block", Value.bool true), ("self", Value.ref "Enumerator" b)])) hb2 hb3
      · exact hashIterSet_restore hh (hX hx).1 (hX hx).2

theorem hashEwiR_le {es : List (Value × Value)} {L0 M i : Nat} {H : Heap} {v : Value} (hM : L0 ≤ M)
    (hr : hashEwiR es M i H v) : hashEwiR es L0 i H v := by
  obtain ⟨p, q, kv, he, hv, hp, hq, hg1, hg2⟩ := hr
  exact ⟨p, q, kv, he, hv, by omega, by omega, hg1, hg2⟩

/-- **Hash の `each_with_index` の Enumerator の `%each_pack`（`HashIterAt` つき）**: `hash_ewi_pack_stopsETXIM` から、その回の
始まりのヒープの長さを忘れた形（`chunkStopsETX_of_ETXM`）。 -/
theorem hash_ewi_pack_stopsETXI {B X : Prop} {W : Nat → Prop} {ms : Methods} {k b a L0 : Nat}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_with_index&") (hbW : ¬ W b) (haW : ¬ W a)
    (hO : EnumObj h b (.ref "Hash" a) (.sym "each_with_index") .nil)
    (hh : hashGet h a = some (es, d, m)) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode j) :
    ChunkStopsETX B X W (· = a) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun s => L0 ≤ s.heap.length) h es.length
      (fun i H v => hashEwiR es L0 i H v ∧ HashIterAt H a es d True) :=
  chunkStopsETX_mono_R (fun _ _ _ ⟨_, ⟨hr, hM⟩, hi⟩ => ⟨hashEwiR_le hM hr, hi⟩)
    (chunkStopsETX_of_ETXM (hash_ewi_pack_stopsETXIM hms0 hms1 hbW haW hO hh hfuel hfit))

/-- `hash_ewi_pack_stopsETXI` から、渡すときの Hash の中身を忘れた形（`chunkStopsETX_mono_R`）。 -/
theorem hash_ewi_pack_stopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k b a L0 : Nat}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_with_index&") (hbW : ¬ W b) (haW : ¬ W a)
    (hO : EnumObj h b (.ref "Hash" a) (.sym "each_with_index") .nil)
    (hh : hashGet h a = some (es, d, m)) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode j) :
    ChunkStopsETX B X W (· = a) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun s => L0 ≤ s.heap.length) h es.length (hashEwiR es L0) :=
  chunkStopsETX_mono_R (fun _ _ _ hr => hr.1) (hash_ewi_pack_stopsETXI hms0 hms1 hbW haW hO hh hfuel hfit)

/-- `assocR` はヒープの末尾に足しても保たれる。 -/
theorem assocR_mono (es : List (Value × Value)) (L0 : Nat) : RMono (assocR es L0) :=
  fun _ _ _ _ ⟨p, kv, he, hv, hp, hg⟩ => ⟨p, kv, he, hv, hp, arrGet_append_list hg _⟩

/-- **Hash の `each` の Enumerator の `with_index(off)` の Enumerator の `%each_pack`**: 番地 `a` の Enumerator が番地 `b` の
Enumerator の `with_index(off)` を覚え、`b` が番地 `ha` の Hash（組の列 `es`）の `%each_assoc` を覚えていれば（`h.each.with_index(off)`）、
`a` の `%each_pack` は `i` 回目に組 `[x, off + i]`（`x` は `es` の `i` 番目の組の新しい配列。`assocR`）を渡す。回しているあいだだけ
Hash の番地 `ha` を書き換え、`break`・例外で抜けても戻す（`ChunkStopsETX`。`wi_chunkStopsETXSG` に `hash_enum_chunkStopsETX` を
重ねる）。番号 `off + j` が整数のモードに収まること。 -/
theorem hash_wi_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b ha L0 : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {off : Int} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hbW : ¬ W b) (haW : ¬ W ha)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" ha)
    (hmeth : Env.lookup fs enumrMeth = .sym "%each_assoc")
    (hh : hashGet h ha = some (es, d, m)) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (off + j)) :
    ChunkStopsETX B X W (· = ha) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => WiRecv s.heap a b off ∧ L0 ≤ s.heap.length) h es.length
      (wiR (assocR es L0) off h.length) :=
  chunkStopsETX_of_ETXSG (wi_chunkStopsETXSG (G := fun _ _ => True) (Pb := fun H => L0 ≤ H.length) hms hwi
    (chunkStopsETXSG_of_ETX (hash_enum_chunkStopsETX (hms _ (by decide)) hbW haW hf hrecv hmeth hh hfuel))
    (assocR_mono es L0) hfit (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial))

end SpinelSem
