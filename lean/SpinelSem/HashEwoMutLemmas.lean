import SpinelSem.EnumrCallLemmas
import SpinelSem.HashEwoLemmas

/-!
# ブロックが受け手の Hash の値を書き換えてよい、Hash の `each_with_object` の Enumerator

docs/decisions/2026-12-11-hash-ewo-pred-rewrite.md。`h.each_with_object(memo).all? { |kv, m| h[m] = 0 if …; … }` のように、利用者の
ブロックが回している最中の受け手の Hash の既にあるキーの値を書き換えると、`%each_assoc` は組をその都度読むので、まだ読んでいない組の
書き換えた値が後で渡る。`hash_ewo_pack_stopsETXI` は Hash の番地を書き換えない約束なので、この形を言えない。

- `HashShape`: Hash の組の数・既定値・動いている `each` の数が変わらない（ブロックが保つ関係 `SR`）
- `HashCntOnly`: Hash の組と既定値は変わらず、数だけが変わってよい（`J`・`Q` が崩れなくてよい書き換え `TR`）
- `hashEwoRM`: `i` 回目の値は `[組の配列, memo]` で、組の配列の中身は、渡すときの Hash の `i` 番目の組
- `blockLoop_assoc_dyn`・`each_assoc_dyn`: 組をその都度読む `%each_assoc`。読む組の列を前もって決めない形（`each_assoc_mut` は決める）
- `hash_ewo_pack_stopsETXS`: Hash の `each_with_object(g)` の Enumerator の `%each_pack`。ブロックは Hash の番地を書き換えてよい
  （`ChunkStopsETXS`）
-/

namespace SpinelSem

/-- **Hash の形が変わらない**: 番地 `a` の Hash の組の数・既定値・動いている `each` の数が `H` と `H'` で同じ（組の値は変わってよい）。 -/
def HashShape (a : Nat) (H H' : Heap) : Prop :=
  ∀ es d c, hashGet H a = some (es, d, c) → ∃ es', hashGet H' a = some (es', d, c) ∧ es'.length = es.length

/-- **Hash の数だけが変わる**: 番地 `a` の Hash の組と既定値が `H` と `H'` で同じ（動いている `each` の数は変わってよい）。 -/
def HashCntOnly (a : Nat) (H H' : Heap) : Prop :=
  ∀ es d c, hashGet H a = some (es, d, c) → ∃ c', hashGet H' a = some (es, d, c')

theorem HashShape.refl (a : Nat) (H : Heap) : HashShape a H H := fun es _ _ hg => ⟨es, hg, rfl⟩

theorem HashShape.trans {a : Nat} {H1 H2 H3 : Heap} (h1 : HashShape a H1 H2) (h2 : HashShape a H2 H3) : HashShape a H1 H3 :=
  fun es d c hg => by
    obtain ⟨es2, hg2, hl2⟩ := h1 es d c hg
    obtain ⟨es3, hg3, hl3⟩ := h2 es2 d c hg2
    exact ⟨es3, hg3, hl3.trans hl2⟩

theorem hashCntOnly_append {a : Nat} {H : Heap} (t : Heap) : HashCntOnly a H (H ++ t) :=
  fun _ _ c hg => ⟨c, hashGet_append_left hg⟩

theorem hashShape_append {a : Nat} {H : Heap} (t : Heap) : HashShape a H (H ++ t) :=
  fun es _ _ hg => ⟨es, hashGet_append_left hg, rfl⟩

theorem hashCntOnly_iterSet (f : Nat → Nat) (a : Nat) (s : St) : HashCntOnly a s.heap (hashIterSet f a s).heap := by
  intro es d c hg
  rw [hashIterSet_heap (heap_of_hashGet hg)]
  have hlt : a < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg)).1
  exact ⟨f c, by simp [hashGet, hlt]⟩

/-- **`[組の配列, memo]` の関係（組をその都度読む形）**: `i` 回目の値 `v` は番地 `L0` 以上の配列 `[.ref "Array" q, g]` で、`q` も番地
`L0` 以上、その中身は、そのときのヒープ `H` の番地 `a` の Hash の `i` 番目の組 `[k, v]`。 -/
def hashEwoRM (a : Nat) (g : Value) (L0 : Nat) : Nat → Heap → Value → Prop :=
  fun i H v => ∃ p q kv es d c, es[i]? = some kv ∧ v = .ref "Array" p ∧ L0 ≤ p ∧ L0 ≤ q ∧
    arrGet H p = some [.ref "Array" q, g] ∧ arrGet H q = some [kv.1, kv.2] ∧ hashGet H a = some (es, d, c)

/-- **組をその都度読む `%each_assoc` の繰り返し**: 回数は `L` で、`i` 回目はそのときの Hash の `i` 番目の組を読む。不変条件 `I i` の
もとで Hash に `i` 番目の組があれば、各回はその組の新しい配列を渡す。 -/
theorem blockLoop_assoc_dyn {blk : List Value → St → Outcome Value} {a L : Nat} {es0 : List (Value × Value)}
    (I : Nat → St → Prop) (Q : Error → St → Prop) (hL : es0.length = L)
    (hh : ∀ i (_ : i < L) s, I i s → ∃ es d m, hashGet s.heap a = some (es, d, m) ∧ es.length = L)
    (hstep : ∀ i (_ : i < L) s es d m (_ : hashGet s.heap a = some (es, d, m)) (hil : i < es.length), I i s →
      (∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
        Q e s')) :
    ∀ n i s, L - i < n → i ≤ L → I i s →
      (∃ ws s', blockLoop (hashSkipW es0 a (hashAssocBlk blk a)) (timesNext L) i n s = (.ok ws, s') ∧ I L s') ∨
      (∃ e s', blockLoop (hashSkipW es0 a (hashAssocBlk blk a)) (timesNext L) i n s = (.error e, s') ∧ Q e s') := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    by_cases hlt : i < L
    · obtain ⟨es, d, m, hb, hel⟩ := hh i hlt s hI
      have hil : i < es.length := by omega
      have he : hashEntry? a [.int i] s = some es[i] := by
        simp [hashEntry?, hb, List.getElem?_eq_getElem hil]
      have hx : hashSkipW es0 a (hashAssocBlk blk a) [.int i] s =
          blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } := by
        simp only [hashSkipW, hashSkipArg, hashGetF, hb, hel, hL, if_true]
        simp only [hashAssocBlk, he, allocO, bindO]
      rcases hstep i hlt s es d m hb hil hI with ⟨v, s1, h1, hI1⟩ | ⟨e, s1, h1, hQ⟩
      · rcases ih (i + 1) s1 (by omega) (by omega) hI1 with ⟨ws, s2, h2, hI2⟩ | ⟨e, s2, h2, hQ⟩
        · exact .inl ⟨v :: ws, s2, by simp [blockLoop, timesNext, hlt, hx, h1, h2], hI2⟩
        · exact .inr ⟨e, s2, by simp [blockLoop, timesNext, hlt, hx, h1, h2], hQ⟩
      · exact .inr ⟨e, s1, by simp [blockLoop, timesNext, hlt, hx, h1], hQ⟩
    · have hi' : i = L := by omega
      subst hi'
      exact .inl ⟨[], s, by simp [blockLoop, timesNext], hI⟩

/-- **組をその都度読む `%each_assoc`**: はじめの Hash の組 `es0` の数だけ回り、`blockLoop_assoc_dyn` の条件のもとで、
`each_assoc_stops` と同じ形で終わる。 -/
theorem each_assoc_dyn {blk : List Value → St → Outcome Value} {a : Nat} {es0 : List (Value × Value)} {d : Value} {m : Nat}
    {bound : Nat} {st : St} (I : Nat → St → Prop) (Q : Error → St → Prop) (h0 : hashGet st.heap a = some (es0, d, m))
    (hh : ∀ i (_ : i < es0.length) s, I i s → ∃ es d m, hashGet s.heap a = some (es, d, m) ∧ es.length = es0.length)
    (hstep : ∀ i (_ : i < es0.length) s es d m (_ : hashGet s.heap a = some (es, d, m)) (hil : i < es.length), I i s →
      (∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
        Q e s'))
    (hbound : es0.length < bound) (hI0 : I 0 (hashIterSet (· + 1) a st)) :
    (∃ s', blockSendO mode blk bound (.ref "Hash" a) enumAssocEach [] st = (.ok (.ref "Hash" a), hashIterSet (· - 1) a s') ∧
      I es0.length s') ∨
    (∃ e s', blockSendO mode blk bound (.ref "Hash" a) enumAssocEach [] st = (brkResult e, hashIterSet (· - 1) a s') ∧
      Q e s') := by
  rcases blockLoop_assoc_dyn (es0 := es0) I Q rfl hh hstep bound 0 _ (by omega) (by omega) hI0 with ⟨ws, s', h, hI⟩ | ⟨e, s', h, hQ⟩
  · exact .inl ⟨s', by simp [blockSendO, enumAssocEach, hashIterO, hashGetF, h0, h], hI⟩
  · refine .inr ⟨e, s', ?_, hQ⟩
    simp only [blockSendO, enumAssocEach, hashIterO, hashGetF, h0, h]
    cases e <;> rfl

/-- 回しているあいだ数を1つ増やしていた Hash（組の数は呼び出しの前と同じ）の数を戻すと、呼び出しの前のヒープ `h` から `W` だけを
書き換え、形も同じヒープになる（`W` は Hash の番地を含む）。 -/
theorem hashShape_restore {W : Nat → Prop} {h : Heap} {s : St} {a : Nat} {es es' : List (Value × Value)} {d : Value} {m : Nat}
    (hh : hashGet h a = some (es, d, m)) (haW : W a) (hu : HeapUpd W h s.heap)
    (hg : hashGet s.heap a = some (es', d, m + 1)) (hl : es'.length = es.length) :
    HeapUpd W h (hashIterSet (· - 1) a s).heap ∧ HashShape a h (hashIterSet (· - 1) a s).heap := by
  rw [hashIterSet_heap (heap_of_hashGet hg)]
  have hlt : a < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg)).1
  refine ⟨hu.trans (HeapUpd.set haW _), fun es0 d0 c0 hg0 => ?_⟩
  rw [hh] at hg0
  simp only [Option.some.injEq, Prod.mk.injEq] at hg0
  obtain ⟨rfl, rfl, rfl⟩ := hg0
  exact ⟨es', by simp [hashGet, hlt], hl⟩

/-- **Hash の `each_with_object(g)` の Enumerator の `%each_pack`（ブロックが Hash の値を書き換えてよい形）**: 番地 `b` の
Enumerator が番地 `a` の Hash（組の列 `es`）の `each_with_object(g)` を覚えていれば、ヒープの長さが `L0` 以上の状態から呼んだ
`%each_pack` は、`i` 回目に、ヒープの末尾に作った新しい配列 `[組の配列, g]` を渡す。組の配列の中身は、渡すときの Hash の `i` 番目の組
（`hashEwoRM`）。ブロックは Hash の番地 `a` を含む `W` を書き換えてよいが、Hash の形（組の数・既定値・動いている `each` の数）は保つ
（`HashShape`）。回しているあいだだけ Hash の数を書き換え、終わったら（`B`・`X` が成り立てば `break`・例外で抜けても）戻す。
呼ぶ側の `J`・`Q` は Hash の数だけの書き換え（`HashCntOnly`）で崩れないこと（`ChunkStopsETXS`）。 -/
theorem hash_ewo_pack_stopsETXS {B X : Prop} {W : Nat → Prop} {ms : Methods} {k b a L0 : Nat} {g : Value}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_with_object&") (hbW : ¬ W b) (haW : W a)
    (hO : EnumObj h b (.ref "Hash" a) (.sym "each_with_object") g)
    (hh : hashGet h a = some (es, d, m)) (hfuel : es.length < c.fuel) :
    ChunkStopsETXS B X W (· = a) (HashShape a) (HashCntOnly a)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some y } s)
      (fun s => L0 ≤ s.heap.length) h es.length (hashEwoRM a g L0) := by
  intro y st J Q hL0 hst hsr hJe hJT hQT hJ0 hy
  obtain ⟨fs, hf, hrecv, hmeth, harg⟩ := hO
  have hf' := hst.fieldsGet hbW hf
  obtain ⟨es1, hha1, hl1⟩ := hsr es d m hh
  have hha : st.heap[a]? = some (.hash es1 d m) := heap_of_hashGet hha1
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
  have hcs : caseSelect c.mode (Value.sym "each_with_object") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 12 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 12 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[12]'_ = enumrCallE true ("each_with_object", true, true) from rfl,
    denote_enumrCallE_each_with_object _ rfl hf' hrecv (by decide)]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv, harg, denoteArgs_cons,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_hash_enum _ _ (by decide)]
  obtain ⟨h4, h5, h6⟩ := hms1
  generalize hYB : yieldBlkO _ _ _ = YB
  simp only [callBlockO]
  rw [table_succ]
  simp only [blockName, methodKey] at h4 h5 h6 ⊢
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_hashEwoB]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, Methods.find?, Expr.hasProcRet, Expr.hasProcRetList,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.lookup, catchRetO, bindO, cmpA]
  have hpr2 : (enumrNewE "each_with_object" (Expr.var "%a")).hasProcRet = false := by decide
  simp only [hpr2]
  rw [sendBlock_hash]
  let Ei : Env := [("%block", Value.bool true), ("self", Value.ref "Hash" a), ("%a", g)]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" b)]
  let ctx : Ctx := { mode := c.mode, fuel := c.fuel, blk := some YB }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM [enumX] [enumX, enumY, cmpVar] (do
      let l ← denoteArgs (table ms (k + 2)) [Expr.var enumX, Expr.var "%a"]; yieldM l)).run ws ctx s
  let Sh : Heap → Prop := fun H => ∃ es', hashGet H a = some (es', d, m + 1) ∧ es'.length = es.length
  let I : Nat → St → Prop := fun i s => s.env = Ei ∧ (∃ F, s.frames = P0 :: F ∧ J i { s with frames := F }) ∧
    HeapUpd W h s.heap ∧ Sh s.heap ∧ L0 ≤ s.heap.length
  let Q' : Error → St → Prop := fun e s =>
    (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∧
      (B → HeapUpd W h s.heap ∧ Sh s.heap) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∧
      (X → HeapUpd W h s.heap ∧ Sh s.heap)
  have hstep : ∀ i (_ : i < es1.length) s es' d' m' (_ : hashGet s.heap a = some (es', d', m')) (hil : i < es'.length), I i s →
      (∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es'[i].1, es'[i].2]] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es'[i].1, es'[i].2]] } = (.error e, s') ∧
        Q' e s') := by
    intro i hi s es' d' m' hg hil ⟨hes, ⟨F, hF, hJs⟩, hhs, ⟨es2, hg2, hl2⟩, hls⟩
    rw [hg2] at hg
    simp only [Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl, rfl⟩ := hg
    let p1 : Nat := s.heap.length
    have hmk : List.lookup blockMarker (Ei.set enumX (.ref "Array" p1)) = some (.bool true) := by
      simp [Ei, Env.set, List.lookup, blockMarker, enumX]
    simp only [blk, Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
      bindParams, List.headD_cons, RubyM.bind_run, hes]
    simp [denoteArgs_cons, denoteArgs_nil, denote, rubym, var, Env.lookup_set_self, yieldM, yieldO, ctx]
    have hla : (Ei.set enumX (Value.ref "Array" (List.length s.heap))).lookup "%a" = g := by
      simp [Ei, Env.set, Env.lookup, List.lookup, enumX]
    rw [hla, hmk]
    subst hYB
    simp only [yieldBlkO, hF]
    simp [blockM, yieldArgs, bindParams, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, arrLit, allocO, yieldM, yieldO, P0,
      Env.set, List.lookup, blockMarker, enumX, enumY]
    let Sy : St := St.mk [("%y", g), ("%x", Value.ref "Array" s.heap.length), ("%block", Value.bool true),
        ("self", Value.ref "Enumerator" b)] s.out
      (s.heap ++ [.arr [es2[i].1, es2[i].2], .arr [.ref "Array" s.heap.length, g]]) F
    have hJy : J i Sy := by
      have := hJe _ _ Sy.env (hJT i _ Sy.heap hJs (by simpa [Sy] using HeapUpd.append (fun x => x = a) s.heap _)
        (by simpa [Sy] using hashCntOnly_append (a := a) (H := s.heap) _))
      simpa [Sy] using this
    have huy : HeapUpd W h Sy.heap := hhs.trans (HeapUpd.append _ _ _)
    have hgy : hashGet Sy.heap a = some (es2, d, m + 1) := hashGet_append_left hg2
    have hRy : hashEwoRM a g L0 i Sy.heap (.ref "Array" (s.heap.length + 1)) := by
      refine ⟨s.heap.length + 1, s.heap.length, es2[i], es2, d, m + 1, List.getElem?_eq_getElem hil, rfl, by omega, hls, ?_, ?_,
        hgy⟩
      · simp [Sy, arrGet]
      · simp [Sy, arrGet]
    have hshape : ∀ H, HashShape a Sy.heap H → Sh H := fun H hs => by
      obtain ⟨es3, hg3, hl3⟩ := hs _ _ _ hgy
      exact ⟨es3, hg3, hl3.trans hl2⟩
    rcases hy i (by omega) Sy _ hJy (huy.mono fun _ h => .inl h) hRy with ⟨v', s2, hY2, he2, hu2, hsr2, hJ2⟩ |
        ⟨d', w, s2, hY2, hd, hB, hQ⟩ | ⟨cl, m', rv, s2, hY2, hX, hQ⟩
    · left
      simp only [Sy] at hY2
      simp [hY2, retToO, handleO, excO]
      have hre : restoreVars Ei ["%x", "%y", cmpVar]
          (("%x", Value.ref "Array" (List.length s.heap)) :: List.filter (fun x => x.fst != "%x") Ei) = Ei := by
        simp [Ei, restoreVars, List.filter, List.lookup, cmpVar]
      have hrp : restoreVars P0 ["%x", "%y"] s2.env = P0 := by
        rw [he2]; simp [P0, Sy, restoreVars, List.filter, List.lookup]
      refine ⟨_, _, ⟨rfl, rfl⟩, hre, ⟨s2.frames, by simp [hrp, P0], by simpa using hJe _ _ _ hJ2⟩, huy.trans hu2,
        hshape _ hsr2, ?_⟩
      have := hu2.1; simp only [Sy, List.length_append] at this; show L0 ≤ s2.heap.length; simp at this; omega
    · right
      simp only [Sy] at hY2
      simp [hY2, retToO, handleO, excO]
      exact ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨d', w, rfl, hd, fun E => by simpa using hQ E⟩, fun hb =>
        ⟨huy.trans (hB hb).1, hshape _ (hB hb).2⟩⟩⟩
    · right
      simp only [Sy] at hY2
      simp [hY2, retToO, handleO, excO]
      exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨⟨cl, m', rv, rfl, fun E => by simpa using hQ E⟩, fun hx =>
        ⟨huy.trans (hX hx).1, hshape _ (hX hx).2⟩⟩⟩
  let S0 : St := { env := Ei, out := st.out, heap := st.heap, frames := P0 :: st.frames }
  have hS0 : hashIterSet (· + 1) a S0 = { S0 with heap := st.heap.set a (.hash es1 d (m + 1)) } := hashIterSet_heap hha
  have hset : HeapUpd (· = a) st.heap (st.heap.set a (.hash es1 d (m + 1))) := HeapUpd.set (W := fun x => x = a) rfl _
  have hI0 : I 0 (hashIterSet (· + 1) a S0) := by
    have htr := hashCntOnly_iterSet (· + 1) a S0
    rw [hS0] at htr ⊢
    have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hha).1
    refine ⟨rfl, ⟨st.frames, rfl, ?_⟩, hst.trans (HeapUpd.set haW _), ⟨es1, by simp [hashGet, hlt], hl1⟩, by simpa using hL0⟩
    simpa using hJT 0 _ _ (hJe 0 st Ei hJ0) hset htr
  rcases each_assoc_dyn (mode := c.mode) (bound := c.fuel) (blk := blk) (st := S0) I Q' (hashGet_of_eq hha)
      (fun i _ s hs => by
        obtain ⟨es', hg', hl'⟩ := hs.2.2.2.1
        exact ⟨es', d, m + 1, hg', by omega⟩) hstep (by omega) hI0 with ⟨s', e, hI'⟩ | ⟨e, s', e2, hk⟩
  · rw [show enumAssocEach = "%each_assoc" from rfl] at e
    obtain ⟨hes, ⟨F, hF, hJn⟩, hh', ⟨esn, hgn, hln⟩, -⟩ := hI'
    obtain ⟨hb2, hb1, hb3⟩ := hashIterSet_upd (f := (· - 1)) (a := a) (s := s')
    have hres := hashShape_restore hh haW hh' hgn hln
    have htr := hashCntOnly_iterSet (· - 1) a s'
    erw [e]
    rw [hb1]
    simp [hes, hF, popFrameO, Ei, List.lookup]
    refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, hres.1, hres.2, ?_⟩⟩
    have := hJe _ _ st.env (hJT _ _ _ hJn (by simpa using hb2) (by simpa using htr))
    rw [hl1] at this
    simpa using this
  · rw [show enumAssocEach = "%each_assoc" from rfl] at e2
    obtain ⟨hb2, hb1, hb3⟩ := hashIterSet_upd (f := (· - 1)) (a := a) (s := s')
    have htr := hashCntOnly_iterSet (· - 1) a s'
    rcases hk with ⟨⟨d', w, rfl, hd, hQ⟩, hB⟩ | ⟨⟨cl, m', rv, rfl, hQ⟩, hX⟩
    · erw [e2]
      have hne : d' ≠ st.frames.length := by omega
      simp [brkResult, hne, popFrameSt]
      refine ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨_, rfl, ?_, fun hb _ _ _ => ?_, fun _ _ _ _ h => by cases h⟩⟩
      · rw [hb1]; simpa using hQT _ _ _ (hQ ((s'.frames.head?).getD [("%block", Value.bool true), ("self", Value.ref "Enumerator" b)])) hb2 htr hb3
      · obtain ⟨hu, esn, hgn, hln⟩ := hB hb
        exact hashShape_restore hh haW hu hgn hln
    · erw [e2]
      simp [brkResult, popFrameSt]
      refine ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨_, rfl, ?_, fun _ _ _ h => (by cases h), fun hx _ _ _ _ => ?_⟩⟩
      · rw [hb1]; simpa using hQT _ _ _ (hQ ((s'.frames.head?).getD [("%block", Value.bool true), ("self", Value.ref "Enumerator" b)])) hb2 htr hb3
      · obtain ⟨hu, esn, hgn, hln⟩ := hX hx
        exact hashShape_restore hh haW hu hgn hln

end SpinelSem
