import SpinelSem.EnumrCallLemmas
import SpinelSem.RangeHashFindLemmas
import SpinelSem.WiRevEachLemmas

/-!
# Hash の `each` の Enumerator（回しているあいだだけ書き換える番地つきの約束）と、その `reverse_each`

docs/decisions/2026-12-08-hash-tmp-write.md。ブロックなしの `h.each` は、Hash と内部のメソッド `%each_assoc` を覚えた Enumerator に
なる。その `%each_pack` は Hash の `%each_assoc` を呼び、組ごとに新しい配列 `[k, v]` を作って渡す。`%each_assoc` は回しているあいだだけ
Hash の「動いている `each` の数」を1つ増やす（`hashIterSet`）ので、約束は `ChunkStopsET`（`T` は Hash の番地）で言う。渡す値は
前もって決まった列ではなく、そのときのヒープの配列なので、値の関係 `assocR` で言う。

- `assocR`: `i` 回目の値は、番地 `L0` 以上の配列で、中身は `i` 番目の組 `[k, v]`
- `hash_each_enumr`: ブロックなしの `h.each` が作る Enumerator
- `hash_enum_chunkStopsETX`: 下の `hash_enum_chunkStopsETB` を例外で抜けたあとにも広げた形（`ChunkStopsETX`）
- `HashHas`・`hash_enum_chunkStopsETXH`: 組の配列を渡すときに、受け手の Hash の組と既定値も変わっていないことを約束に足した形
  （docs/decisions/2026-12-10-hash-has-enumr.md）。`hash_enum_chunkStopsETX` はその系、`hash_enum_chunkStopsETH` は `B`・`X` が偽の形
- `hash_enum_chunkStopsETB`: その Enumerator の `%each_pack` は組の配列を順に渡す（`break`・例外で抜けてよい）。`break` で抜けたあとも
  Hash の番地が戻る（`ChunkStopsETB`。docs/decisions/2026-12-09-hash-break-restore.md）。`B` のない `hash_enum_chunkStopsET` はその系
- `hashIterSet_restore`: 回しているあいだ増やした `each` の数を戻すと、`h` から `W` だけを書き換えたヒープになる
- `hash_each_reverse_each_stopsE`: その Enumerator の `reverse_each { ... }` は組の配列を後ろから渡す（`enumr_reverse_each_stopsGHT` から）
- `hash_wi_reverse_each_stopsE`: その Enumerator の `with_index(o)` を `reverse_each { ... }` で回すと、組 `[組の配列, 位置]` を後ろから渡す
  （`wi_reverse_each_stopsELRT` から）
-/

namespace SpinelSem

/-- **組の配列の関係**: `i` 回目の値 `v` は、番地 `L0` 以上の配列で、中身は `es` の `i` 番目の組 `[k, v]`。 -/
def assocR (es : List (Value × Value)) (L0 : Nat) : Nat → Heap → Value → Prop :=
  fun i H v => ∃ p kv, es[i]? = some kv ∧ v = .ref "Array" p ∧ L0 ≤ p ∧ arrGet H p = some [kv.1, kv.2]

/-- **番地 `a` が組の列 `es`・既定値 `d` の Hash であること**（動いている `each` の数は問わない）。回しているあいだも Hash の組は
変わらないので、ブロックは受け手の Hash を `h[k]` などで読める。 -/
def HashHas (H : Heap) (a : Nat) (es : List (Value × Value)) (d : Value) : Prop := ∃ m, hashGet H a = some (es, d, m)

/-- `assocR` は、値の配列を書き換えないヒープの書き換えで崩れない。 -/
theorem assocR_stab {W : Nat → Prop} {es : List (Value × Value)} {L0 i : Nat} {H H' : Heap} {v : Value}
    (hW : ∀ j, W j → j < L0) (hr : assocR es L0 i H v) (hu : HeapUpd W H H') : assocR es L0 i H' v := by
  obtain ⟨p, kv, he, hv, hp, hg⟩ := hr
  exact ⟨p, kv, he, hv, hp, hu.arrGet (fun hw => by have := hW p hw; omega) hg⟩

theorem hashGet_upd {W : Nat → Prop} {H H' : Heap} {a : Nat} {x : List (Value × Value) × Value × Nat}
    (hu : HeapUpd W H H') (hw : ¬ W a) (hg : hashGet H a = some x) : hashGet H' a = some x := by
  obtain ⟨es, d, n⟩ := x
  exact hashGet_of_eq (hu.getElem? hw (heap_of_hashGet hg))

/-- `each` の数を変えるのは、Hash の番地 `a` だけの書き換え。 -/
theorem hashIterSet_upd {f : Nat → Nat} {a : Nat} {s : St} :
    HeapUpd (· = a) s.heap (hashIterSet f a s).heap ∧ hashIterSet f a s = { s with heap := (hashIterSet f a s).heap } ∧
      (hashIterSet f a s).heap.length = s.heap.length := by
  unfold hashIterSet
  split
  · exact ⟨HeapUpd.set (W := fun x => x = a) rfl _, rfl, by simp [St.setHeap]⟩
  · exact ⟨HeapUpd.refl _ _, rfl, rfl⟩

/-- 回しているあいだ `each` の数を1つ増やしていた Hash を戻すと、`h` から `W` だけを書き換えたヒープになる: `s` が `h` から `W` と
Hash の番地 `a` だけを書き換えたもので、`a` の `each` の数が `h` より1つ多いなら、`each` の数を1つ減らしたヒープは `h` から `W` だけを
書き換えたもの。 -/
theorem hashIterSet_restore {W : Nat → Prop} {h : Heap} {s : St} {a : Nat} {es : List (Value × Value)} {d : Value} {m : Nat}
    (hh : hashGet h a = some (es, d, m)) (hu : HeapUpd (fun j => W j ∨ j = a) h s.heap)
    (hg : hashGet s.heap a = some (es, d, m + 1)) : HeapUpd W h (hashIterSet (· - 1) a s).heap := by
  rw [hashIterSet_heap (heap_of_hashGet hg)]
  refine ⟨by simpa using hu.1, fun j hj hw => ?_⟩
  by_cases hja : j = a
  · subst hja
    rw [List.getElem?_set_self (by have := hu.1; omega)]
    exact (heap_of_hashGet hh).symm
  · rw [List.getElem?_set_ne (Ne.symm hja)]
    exact hu.2 j hj (fun h => h.elim hw hja)

instance : EnumBuiltin "Hash" "%each_assoc" true := ⟨by decide, by decide⟩

theorem builtinEnumTarget_hashEach :
    builtinEnumTarget? "Hash#each" = some (enumrMakerM "Hash" ("each", "%each_assoc", false), false) := by
  kernel_rfl

/-- **ブロックなしの `h.each`** は、ヒープの末尾に、Hash と `%each_assoc` を覚えた Enumerator を作る。 -/
theorem hash_each_enumr {ms : Methods} {k a : Nat} {c : Ctx} {st : St} (hms : EnumrFree ms) (hr : NoDef ms "Hash#each") :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Hash" a) "each" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .ref "Hash" a ∧
      Env.lookup fs enumrMeth = .sym "%each_assoc" := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hfb : enumFallback "Hash" "each" false = true := by decide
  simp [dispatch, dispatchO, hfb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_hashEach, invokeBuiltinO, invokeDefO, enumrMakerM,
    enumMethod, enumrNewE]
  simp [denote, rubym, selfVal, evalSelf, liftE, selfKey, denoteArgs_cons, denoteArgs_nil, newObj, ctorName,
    methodKey]
  have hpr : (Expr.new "Enumerator" [Expr.self, Expr.sym "%each_assoc", Expr.nil]).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false, table_succ]
  simp [List.lookup, invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]

/-- **Hash の `each` の Enumerator の `%each_pack`（回しているあいだだけ Hash の番地を書き換える形）**: 番地 `b` の Enumerator が
番地 `a` の Hash（組の列 `es`）の `%each_assoc` を覚えていれば、`%each_pack` は `i` 回目に、ヒープの末尾に作った新しい配列
`[k, v]`（`es` の `i` 番目の組）を渡す。呼ぶときのヒープの長さが `L0` 以上なら、組の配列の番地も `L0` 以上（`assocR es L0`）。
回しているあいだだけ Hash の番地 `a` を書き換え（動いている `each` の数）、終わったら（`break`・例外で抜けても）戻す。ブロックは成功して
進むか、`break` か例外で抜けてよい。ブロックは Enumerator `b` と Hash `a` のほかの番地 `W` を書き換えてよい。`B`（`X`）が成り立ち、
ブロックが `break`（例外）で抜けるときも `W` だけを書き換えるなら、`break`（例外）で止まったときのヒープも `h` から `W` だけを
書き換えたもの（Hash の番地は戻っている。`ChunkStopsETX`）。 -/
theorem hash_enum_chunkStopsETXH {B X : Prop} {W : Nat → Prop} {ms : Methods} {k b a L0 : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hbW : ¬ W b) (haW : ¬ W a)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "%each_assoc")
    (hh : hashGet h a = some (es, d, m)) (hfuel : es.length < c.fuel) :
    ChunkStopsETX B X W (· = a) (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun s => L0 ≤ s.heap.length) h es.length
      (fun i H v => assocR es L0 i H v ∧ HashHas H a es d) := by
  intro y st J Q hL0 hst hJe hJT hQT hJ0 hy
  dsimp only
  have hf' := hst.fieldsGet hbW hf
  have hha : st.heap[a]? = some (.hash es d m) := hst.getElem? haW (heap_of_hashGet hh)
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
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  have hcs : caseSelect c.mode (Value.sym "%each_assoc") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 18 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 18 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[18]'_ = _ from enumrCallE_assoc]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_hash]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" b)]
  let c' : Ctx := { mode := c.mode, fuel := c.fuel, blk := some y }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM [enumX] [enumX, enumY] (do let l ← denoteArgs (table ms (k + 1)) [Expr.var enumX]; yieldM l)).run ws c' s
  let I : Nat → St → Prop := fun i s => J i s ∧ HeapUpd (fun j => W j ∨ j = a) h s.heap ∧ s.env = P0 ∧
    hashGet s.heap a = some (es, d, m + 1) ∧ L0 ≤ s.heap.length
  let Q' : Error → St → Prop := fun e s => (∃ d0 w, e = .brkOut d0 w ∧ Q e s ∧
      (B → HeapUpd (fun j => W j ∨ j = a) h s.heap ∧ hashGet s.heap a = some (es, d, m + 1))) ∨
    ∃ cl m0 rv, e = .exc cl m0 rv ∧ (∀ (E : Env), Q e { s with env := E }) ∧
      (X → HeapUpd (fun j => W j ∨ j = a) h s.heap ∧ hashGet s.heap a = some (es, d, m + 1))
  have hstep : ∀ i (hi : i < es.length) s, I i s →
      (∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
        Q' e s') := by
    intro i hi s ⟨hJs, hhs, hes, hhg, hls⟩
    let v : Value := .ref "Array" s.heap.length
    let s1 : St := { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] }
    have hJ1 := hJe i s1 (P0.set enumX v) (hJT i s _ hJs (HeapUpd.append _ _ _))
    have hhs1 : HeapUpd (fun j => W j ∨ j = a) h s1.heap := hhs.trans (HeapUpd.append _ _ _)
    have hR : assocR es L0 i { s1 with env := P0.set enumX v }.heap v :=
      ⟨s.heap.length, es[i], List.getElem?_eq_getElem hi, rfl, hls, by simp [s1, arrGet]⟩
    have hmk : List.lookup blockMarker (P0.set enumX v) = some (.bool true) := by
      simp [P0, Env.set, List.lookup, blockMarker, enumX]
    rcases hy i hi _ v hJ1 hhs1 ⟨hR, m + 1, hashGet_append_left hhg⟩ with ⟨v', s', e1, he1, hh1, hJ2⟩ | ⟨d', w, s', e1, -, hB, hQ⟩ | ⟨cl, m0, rv, s', e1, hX, hQ⟩
    · left
      refine ⟨v', { s' with env := P0 }, ?_, ⟨hJe _ _ _ hJ2, hhs1.trans (hh1.mono fun _ h => .inl h), rfl,
        hashGet_upd hh1 haW (hashGet_append_left hhg), by have := hh1.1; simp only [s1, List.length_append] at this; show L0 ≤ s'.heap.length; omega⟩⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', e1, Env.lookup_set_self, s1, v]
      rw [he1]; simp [P0, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      refine ⟨_, { s' with env := restoreVars s.env [enumX, enumY] s'.env }, ?_, .inl ⟨d', w, rfl, hQ _, fun hb =>
        ⟨hhs1.trans ((hB hb).mono fun _ h => .inl h), hashGet_upd (hB hb) haW (hashGet_append_left hhg)⟩⟩⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', e1, Env.lookup_set_self, s1, v]
    · right
      refine ⟨.exc cl m0 rv, { s' with env := restoreVars P0 [enumX, enumY] s'.env }, ?_,
        .inr ⟨cl, m0, rv, rfl, fun E => by simpa using hQ E, fun hx =>
          ⟨hhs1.trans ((hX hx).mono fun _ h => .inl h), hashGet_upd (hX hx) haW (hashGet_append_left hhg)⟩⟩⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', e1, Env.lookup_set_self, s1, v]
  let S0 : St := { env := P0, out := st.out, heap := st.heap, frames := st.frames }
  have hS0 : hashIterSet (· + 1) a S0 = { S0 with heap := st.heap.set a (.hash es d (m + 1)) } := hashIterSet_heap hha
  have hset : HeapUpd (· = a) st.heap (st.heap.set a (.hash es d (m + 1))) := HeapUpd.set (W := fun x => x = a) rfl _
  have hI0 : I 0 (hashIterSet (· + 1) a S0) := by
    rw [hS0]
    refine ⟨hJT 0 _ _ (hJe 0 st P0 hJ0) hset, (hst.mono fun _ h => .inl h).trans (hset.mono fun _ h => .inr h), rfl,
      hashGet_of_eq ?_, by simpa using hL0⟩
    have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hha).1
    simp [hlt]
  rcases each_assoc_stops (mode := c.mode) (bound := c.fuel) (blk := blk) (st := S0) I Q' (hashGet_of_eq hha) (fun i s hs => hs.2.2.2.1)
      hstep hfuel hI0 with ⟨s', e, hJ', hh', -, hg', -⟩ | ⟨e, s', e2, hk⟩
  · have hb1 : hashIterSet (· - 1) a s' = { s' with heap := s'.heap.set a (.hash es d m) } :=
      hashIterSet_heap (heap_of_hashGet hg')
    have hb2 : HeapUpd (· = a) s'.heap (s'.heap.set a (.hash es d m)) := HeapUpd.set (W := fun x => x = a) rfl _
    refine ⟨.ok (.ref "Hash" a), { s' with env := st.env, heap := s'.heap.set a (.hash es d m) }, ?_,
      .inl ⟨⟨_, rfl⟩, rfl, ?_, hJe _ _ _ (hJT _ _ _ hJ' hb2)⟩⟩
    · show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
        | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
      rw [show enumAssocEach = "%each_assoc" from rfl] at e
      rw [e, hb1]; rfl
    · refine ⟨by simpa using hh'.1, fun j hj hw => ?_⟩
      by_cases hja : j = a
      · subst hja
        rw [List.getElem?_set_self (by have := hh'.1; omega)]
        exact (heap_of_hashGet hh).symm
      · rw [List.getElem?_set_ne (Ne.symm hja)]
        exact hh'.2 j hj (fun h => h.elim hw hja)
  · obtain ⟨hb2, hb1, hb3⟩ := hashIterSet_upd (f := (· - 1)) (a := a) (s := s')
    rw [show enumAssocEach = "%each_assoc" from rfl] at e2
    rcases hk with ⟨d', w, rfl, hQ, hB⟩ | ⟨cl, m0, rv, rfl, hQ, hX⟩
    · refine ⟨_, _, ?_, .inr ⟨_, rfl, hQT _ _ _ hQ hb2 hb3, fun hb _ _ _ => ?_, fun _ _ _ _ h => by cases h⟩⟩
      · show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
            | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
        rw [e2, hb1]; rfl
      · exact hashIterSet_restore hh (hB hb).1 (hB hb).2
    · refine ⟨_, _, ?_, .inr ⟨_, rfl, by simpa using hQT _ _ _ (hQ s'.env) hb2 hb3, fun _ _ _ h => (by cases h),
        fun hx _ _ _ _ => ?_⟩⟩
      · show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
            | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
        rw [e2, hb1]; rfl
      · exact hashIterSet_restore hh (hX hx).1 (hX hx).2

/-- `hash_enum_chunkStopsETXH` から、渡すときの Hash の中身（`HashHas`）を忘れた形（`chunkStopsETX_mono_R`）。 -/
theorem hash_enum_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k b a L0 : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hbW : ¬ W b) (haW : ¬ W a)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "%each_assoc")
    (hh : hashGet h a = some (es, d, m)) (hfuel : es.length < c.fuel) :
    ChunkStopsETX B X W (· = a) (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun s => L0 ≤ s.heap.length) h es.length (assocR es L0) :=
  chunkStopsETX_mono_R (fun _ _ _ hr => hr.1) (hash_enum_chunkStopsETXH hms0 hbW haW hf hrecv hmeth hh hfuel)

/-- `hash_enum_chunkStopsETXH` の `break`・例外のあとの性質を使わない形（`B`・`X` が偽）。ブロックは渡された組の配列のほかに、
受け手の Hash の組 `es` と既定値 `d` を読める（`HashHas`）。 -/
theorem hash_enum_chunkStopsETH {W : Nat → Prop} {ms : Methods} {k b a L0 : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hbW : ¬ W b) (haW : ¬ W a)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "%each_assoc")
    (hh : hashGet h a = some (es, d, m)) (hfuel : es.length < c.fuel) :
    ChunkStopsET W (· = a) (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun s => L0 ≤ s.heap.length) h es.length
      (fun i H v => assocR es L0 i H v ∧ HashHas H a es d) :=
  chunkStopsET_of_B (chunkStopsETB_of_X (hash_enum_chunkStopsETXH hms0 hbW haW hf hrecv hmeth hh hfuel))

/-- **Hash の `each` の Enumerator の `%each_pack`（`break` のあとも Hash の番地が戻る形）**: `hash_enum_chunkStopsETX` の
`X` が偽の場合（`chunkStopsETB_of_X`）。 -/
theorem hash_enum_chunkStopsETB {B : Prop} {W : Nat → Prop} {ms : Methods} {k b a L0 : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hbW : ¬ W b) (haW : ¬ W a)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "%each_assoc")
    (hh : hashGet h a = some (es, d, m)) (hfuel : es.length < c.fuel) :
    ChunkStopsETB B W (· = a) (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun s => L0 ≤ s.heap.length) h es.length (assocR es L0) :=
  chunkStopsETB_of_X (hash_enum_chunkStopsETX hms0 hbW haW hf hrecv hmeth hh hfuel)

/-- **Hash の `each` の Enumerator の `%each_pack`（回しているあいだだけ Hash の番地を書き換える形）**: `hash_enum_chunkStopsETB` の
`B` が偽の場合（`chunkStopsET_of_B`）。 -/
theorem hash_enum_chunkStopsET {W : Nat → Prop} {ms : Methods} {k b a L0 : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hbW : ¬ W b) (haW : ¬ W a)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "%each_assoc")
    (hh : hashGet h a = some (es, d, m)) (hfuel : es.length < c.fuel) :
    ChunkStopsET W (· = a) (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun s => L0 ≤ s.heap.length) h es.length (assocR es L0) :=
  chunkStopsET_of_B (hash_enum_chunkStopsETB hms0 hbW haW hf hrecv hmeth hh hfuel)

/-- **Hash の `each` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形）**: 番地 `b` の Enumerator が番地 `a` の Hash
（組の列 `es`）の `%each_assoc` を覚えていれば（ブロックなしの `h.each`）、ヒープの長さが `L` の状態から呼んだ `b` の
`reverse_each { ... }` は、`i` 回目に、番地 `L + 1` 以上の配列 `[k, v]`（`es` の `es.length - 1 - i` 番目の組）を渡す。ブロックは成功して
進むか、`break` か例外で抜けてよい。ブロックが書き換えてよい番地 `W` は、呼び出しより後ろで `L` より前にあること。組を集めるあいだだけ
Hash の番地を書き換えるが、ブロックに渡すときには戻っている（`enumr_reverse_each_stopsGHT`）。 -/
theorem hash_each_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k b a L : Nat} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hrev : NoDef ms "Enumerator#reverse_each&") (hms0 : NoDef ms "Enumerator#%each_pack&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "%each_assoc") (hh : hashGet h a = some (es, d, m))
    (hfuel : es.length < c.fuel) (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807) :
    ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Enumerator#reverse_each") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun s => s.heap.length = L) h es.length (revR es.length (assocR es (L + 1))) := by
  have hbl := fieldsGet_lt hf
  have hal : a < h.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hlt : ∀ {q}, q < h.length → ¬ (W q ∨ q = L) :=
    fun hq hw => hw.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)
  have hin := hash_enum_chunkStopsET (W := fun j => W j ∨ j = L) (k := k) (L0 := L + 1) hms0 (hlt hbl) (hlt hal)
    hf hrecv hmeth hh hfuel
  have hin' : ChunkStopsWT (fun j => W j ∨ j = L) (· = a)
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some y } s)
      (fun s => s.heap.length = L + 1) h es.length (assocR es (L + 1)) :=
    fun y st J Q hP => chunkStopsWT_of_ET hin y st J Q (by omega)
  exact chunkStopsE_weakenR (fun _ _ _ h => h.1)
    (enumr_reverse_each_stopsGHT (Win := fun j => W j ∨ j = L) (T := (· = a)) (Rin := assocR es (L + 1))
      (Rout := assocR es (L + 1)) (M := 0) (k := k) hrev hfuel hmode
      (fun hw => by have := (hW L hw).2; omega) (fun j hj => hj.elim .inl (fun h => .inr (h ▸ hL))) (fun _ h => .inl h)
      (.inr rfl) (fun j hj => by subst hj; exact hlt hal) (fun j hj => by subst hj; exact hal) (fun _ _ _ h => h)
      (fun _ _ _ _ hr hu => assocR_stab (fun j hj => by
        rcases hj with (hw | hw) | hw
        · have := (hW j hw).2; omega
        · omega
        · omega) hr hu)
      (fun _ _ _ _ => Nat.zero_le _) hin')

/-- **Hash の `each` の Enumerator の `with_index(o)` を `reverse_each { ... }` で回す（例外で抜けてよい形）**: 番地 `a` の Enumerator が
番地 `b` の Enumerator の `with_index(o)` を覚え、`b` が番地 `ha` の Hash（組の列 `es`）の `%each_assoc` を覚えていれば
（`h.each.with_index(o)`）、ヒープの長さが `L` の状態から呼んだ `a` の `reverse_each { ... }` は、`i` 回目に組 `[x, o + (n - 1 - i)]`
（`n` は組の数。`x` は番地 `L + 1` 以上の配列 `[k, v]` で、`es` の `n - 1 - i` 番目の組）を渡す。ブロックは成功して進むか、`break` か
例外で抜けてよい。ブロックが書き換えてよい番地 `W` は、呼び出しより後ろで `L` より前にあること。 -/
theorem hash_wi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b ha L : Nat} {o : Int} {fs : List (String × Value)}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hwr : WiRecv h a b o)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" ha)
    (hmeth : Env.lookup fs enumrMeth = .sym "%each_assoc") (hh : hashGet h ha = some (es, d, m))
    (hfuel : es.length < c.fuel) (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 5) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h es.length
      (revR es.length (wiR (assocR es (L + 1)) o (L + 1))) := by
  have hbl := fieldsGet_lt hf
  have hal : ha < h.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hlt : ∀ {q}, q < h.length → ¬ (W q ∨ q = L) :=
    fun hq hw => hw.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)
  refine wi_reverse_each_stopsELRT (T := (· = ha)) (Pb := fun H => L + 1 ≤ H.length) hms hwi hrev hW hL hwr
    (fun j hj hw => by subst hj; have := (hW _ hw).1; omega) (fun j hj => by subst hj; exact hal)
    (fun H hu hH => ⟨by omega, ?_⟩) (fun _ _ _ _ ⟨p, kv, he, hv, hp, hg⟩ => ⟨p, kv, he, hv, hp, arrGet_append_list hg _⟩)
    (fun _ _ _ _ hr hu => assocR_stab (fun j hj => by
        rcases hj with (hw | hw) | hw
        · have := (hW j hw).2; omega
        · omega
        · omega) hr hu) hfuel hmode hfit
  exact hash_enum_chunkStopsET (k := k) (L0 := L + 1) (hms _ (by decide)) (hlt hbl) (hlt hal)
    (hu.fieldsGet (hlt hbl) hf) hrecv hmeth (hashGet_upd hu (hlt hal) hh) hfuel

end SpinelSem
