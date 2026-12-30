import SpinelSem.EnumrCallLemmas
import SpinelSem.EnumrSliceNextLemmas
import SpinelSem.ReverseEachLemmas
import SpinelSem.TmpWriteProtocol

/-!
# Enumerator を受け手にした `reverse_each` の一般の仕様と `next`

docs/decisions/2026-12-07-enumerator-rev-next.md。`each_slice`・`each_cons` と同じ組み立てで、
Enumerator の `reverse_each` の本体（`%each_pack` で値を新しい配列 `%r` に集め、`%j` を長さから 1 ずつ減らして `%r[%j]` を
`yield`）をたどる。

- `enumr_reverse_each_stopsW`: Enumerator の `reverse_each { ... }` は、受け手の値の列 `ys` を後ろから（`ys.reverse`）渡す
- `enumr_rev_enumr_packStopsW`: その Enumerator の `%each_pack` も同じ
- `enumr_reverse_each_enumr`: ブロックなしの `e.reverse_each` は、`e` と `reverse_each` を覚えた Enumerator を作る
- `times_rev_next`・`times_rev_next_end`: `n.times.reverse_each` の `next` と StopIteration
-/

namespace SpinelSem

/-! ## Enumerator の `reverse_each { ... }`（Enumerable の本体） -/

/-- `n` 個の値を後ろから渡す: `i` 番目に渡す値は、`R` の `n - 1 - i` 番目の値。 -/
def revR (n : Nat) (R : Nat → Heap → Value → Prop) : Nat → Heap → Value → Prop :=
  fun i H v => ∃ _ : i < n, R (n - 1 - i) H v

theorem revR_seqR {ys : List Value} {i : Nat} {H : Heap} {v : Value} (hr : revR ys.length (seqR ys) i H v) :
    seqR ys.reverse i H v := by
  obtain ⟨hi, hj, rfl⟩ := hr
  exact ⟨by simpa using hi, by simp [List.getElem_reverse]⟩

/-- Enumerator の `reverse_each` の本体（Enumerable の `reverse_each` の `each` を `%each_pack` にし、ブロックなしなら Enumerator を
作る形）。 -/
def enumrRevBody : Expr :=
  .ite .blockGiven
    (.seq enumToAEPack (.seq (.assign enumJ (.send (.var enumR) "length" []))
      (.seq (.whileLoop (.binop .gt (.var enumJ) (.int 0))
          (.seq (.assign enumJ (.binop .sub (.var enumJ) (.int 1))) (.yield [.send (.var enumR) "[]" [.var enumJ]])))
        .self)))
    (enumrNewE "reverse_each" .nil)
where
  enumToAEPack : Expr :=
    .seq (.assign enumR (.arr [])) (.seq (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar]
      (enumPushE enumR (.var enumX))) (.var enumR))

theorem builtinEnumTarget_enumrRev :
    builtinEnumTarget? "Enumerator#reverse_each&" =
      some (enumMethod "Enumerator" "reverse_each" [] [] enumrRevBody, true) := by
  kernel_rfl

/-- **Enumerator の `reverse_each { ... }` の一般形（中が回しているあいだだけ番地を書き換える形）**: `enumr_reverse_each_stopsGH` の、
中の `%each_pack` の約束を `ChunkStopsWT`（回しているあいだだけ番地 `T` を書き換え、終わったら戻す）で受け取る形。`T` は呼び出しの前から
あるヒープ `h` の中の番地で、`Win` と重ならないこと（Hash の「動いている `each` の数」の番地）。中は値を集め終えたときに `T` を戻して
いるので、利用者のブロックに値を渡すときのヒープは、ふつうの `reverse_each` と同じく呼び出しの前のヒープから `W` だけを書き換えたもの
になる。渡す値の関係 `Rout` は、`Win` と `T` の番地の書き換えで崩れないこと。`T` が空の場合が `enumr_reverse_each_stopsGH`。 -/
theorem enumr_reverse_each_stopsGHT {W Win T : Nat → Prop} {Rin Rout : Nat → Heap → Value → Prop} {ms : Methods}
    {k a L M n : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Enumerator#reverse_each&") (hfuel : n < c.fuel)
    (hmode : c.mode = .cruby ∨ n < 9223372036854775807)
    (hWL : ¬ W L) (hWin : ∀ j, Win j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Win j) (hfirst : Win L)
    (hTW : ∀ j, T j → ¬ Win j) (hTl : ∀ j, T j → j < h.length)
    (hRin : ∀ i H v, Rin i H v → Rout i H v)
    (hstab : ∀ i H H' v, Rout i H v → HeapUpd (fun j => Win j ∨ T j) H H' → Rout i H' v)
    (hM : ∀ i H v, Rin i H v → M ≤ H.length)
    (hin : ChunkStopsWT Win T
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L + 1) h n Rin) :
    ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h n
      (fun i H v => revR n Rout i H v ∧ L < H.length ∧ M ≤ H.length) := by
  intro Y st J Q hL hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrRevBody.hasProcRet = false := by decide
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrRev]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [enumrRevBody, enumrRevBody.enumToAEPack, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym,
    arrLit, allocO, Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, withHomeO, enumPushE,
    selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, bindO]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  let q0 := st.heap.length
  let E1 : Env := [("%r", .ref "Array" q0), ("%block", .bool true), ("self", .ref "Enumerator" a)]
  let B := yieldBlkO [enumX] [enumX, enumY, cmpVar] ((var "%r" >>= fun __do_lift => do
      let __do_lift_1 ← denoteArgs (table ms (k + 2)) [Expr.var enumX]
      dispatch (table ms (k + 2)) __do_lift "<<" __do_lift_1) { mode := c.mode, fuel := c.fuel, blk := some Y })
  -- 集める途中の不変条件: `i` 個を `%r`（番地 `q0`）に集めたあと
  let J' : Nat → St → Prop := fun i s => ∃ E, s.frames = E :: st.frames ∧
    List.lookup "%r" E = some (.ref "Array" q0) ∧ List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧
    List.lookup "%c" E = none ∧ List.lookup "self" E = some (.ref "Enumerator" a) ∧
    List.lookup blockMarker E = some (.bool true) ∧ HeapUpd T st.heap s.heap ∧
    (∃ vs : List Value, vs.length = i ∧ arrGet s.heap q0 = some vs ∧ ∀ j (hj : j < vs.length), Rout j s.heap vs[j]) ∧
    s.out = st.out ∧
    (0 < i → M ≤ s.heap.length)
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [.arr []]) (E1 :: st.frames)) :=
    ⟨E1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, HeapUpd.append _ _ _, ⟨[], rfl, by simp [arrGet, q0], fun _ hj => absurd hj (by simp)⟩, rfl,
      fun h => absurd h (Nat.lt_irrefl 0)⟩
  obtain ⟨r, s1, hrun, hcase⟩ := hin B (St.mk E1 st.out (st.heap ++ [.arr []]) (E1 :: st.frames)) J' (fun _ _ => False)
    (by simp [hL]) ((hst.mono hWW).trans (HeapUpd.append _ _ _))
    (fun _ _ e ⟨E, hs⟩ => ⟨E, hs⟩)
    (fun _ _ H2 ⟨E, hF, h1, h2, h3, h4, h5, h6, hH, ⟨vs, hvl, hg, hRv⟩, ho, hMi⟩ hu2 =>
      ⟨E, hF, h1, h2, h3, h4, h5, h6, hH.trans hu2,
        ⟨vs, hvl, hu2.arrGet (fun hq => absurd (hTl _ hq) (by have := hst.1; show ¬ st.heap.length < h.length; omega)) hg,
          fun j hj => hstab _ _ _ _ (hRv j hj) (hu2.mono fun _ h => .inr h)⟩, ho,
        fun hi => by have := hMi hi; have := hu2.1; simp; omega⟩)
    (fun _ _ _ hf => hf.elim) hJ'0
    (by
      intro i hi s v ⟨E, hF, hr, hx, hy, hc, hself, hm, hH, ⟨vs, hvl, hg, hRv⟩, ho, _⟩ _ hR
      have hMs := hM i s.heap v hR
      have hRo := hRin i s.heap v hR
      left
      have hql : q0 < s.heap.length := arrGet_lt hg
      have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" q0 :=
        Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)
      have hpush : arraySendO c.mode q0 "<<" [v] { s with env := E.set "%x" v, frames := st.frames } =
          (.ok (.ref "Array" q0), { s with env := E.set "%x" v, frames := st.frames, heap := s.heap.set q0 (.arr (vs ++ [v])) }) := by
        simp [arraySendO, hg, St.setHeap]
      have hset : HeapUpd Win s.heap (s.heap.set q0 (.arr (vs ++ [v]))) := HeapUpd.set (by simp only [q0, hL]; exact hfirst) _
      refine ⟨.ref "Array" q0, St.mk s.env s.out (s.heap.set q0 (.arr (vs ++ [v])))
        (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: st.frames), ?_, rfl, ?_, ?_⟩
      · dsimp only [B]
        rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
          Env.lookup_set_self, dispatch_array, hpush]
      · exact hset
      · refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), rfl, ?_, ?_, ?_, ?_, ?_, ?_,
          HeapUpd.set_ge _ (Nat.le_refl _) hH, ?_, ho, fun _ => by simpa using hMs⟩
        all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
        · simp [lookup_set_ne, hr]
        · simp
        · simp
        · simp
        · simp [lookup_set_ne, hself]
        · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
        · refine ⟨vs ++ [v], by simp [hvl], arrGet_set_self hql _, fun j hj => ?_⟩
          rcases Nat.lt_or_ge j vs.length with hjv | hjv
          · rw [List.getElem_append_left hjv]; exact hstab _ _ _ _ (hRv j hjv) (hset.mono fun _ h => .inl h)
          · have hj' : j = vs.length := by simp at hj; omega
            subst hj'
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            rw [hvl]; exact hstab _ _ _ _ hRo (hset.mono fun _ h => .inl h))
  obtain ⟨x, rfl, he1, hu1, E, hF, hr, hx, hy, hc, hself, hm, hHT, ⟨ys, hvl, hg, hRv⟩, ho, hMn⟩ :=
    hcase.resolve_right (fun ⟨_, _, hf⟩ => hf)
  obtain ⟨t, hH⟩ := heapUpd_restore (fun j hj hw => hTW j hj hw) hTl (hst.mono hWW) hHT hu1
  subst hvl
  have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) hrun hF
  erw [hcb]
  have hr' : List.lookup "%r" E = some (.ref "Array" q0) := hr
  simp [hr', dispatch_array, arraySendO, hg]
  let L := ys.length
  let Ej : Nat → Env := fun j => Env.set E enumJ (.int j)
  have hfits := fits_of_n hmode
  have hEr : ∀ v, (E.set enumJ v).lookup "%r" = .ref "Array" q0 := fun v =>
    Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)
  have hEs : ∀ v, List.lookup "self" (E.set enumJ v) = some (.ref "Enumerator" a) := fun v => by
    rw [lookup_set_ne _ _ (by decide)]; exact hself
  have hEm : ∀ v, List.lookup blockMarker (E.set enumJ v) = some (.bool true) := fun v => by
    rw [lookup_set_ne _ _ (by decide)]; exact hm
  have hEj : ∀ j, (Ej j).lookup enumJ = .int j := fun j => Env.lookup_set_self _ _ _
  have hEjj : ∀ j v, (Ej j).set enumJ v = Env.set E enumJ v := fun j v => Env.set_set _ _ _ _
  simp only [whileM]
  generalize hW : whileLoop _ _ _ _ _ = Wr
  have hu1' : HeapUpd W h s1.heap := heapUpd_tail_iff.1 (hu1.mono hWin)
  let P : Nat → St → Prop := fun i s => s.env = Ej (L - i) ∧ HeapUpd W h s.heap ∧ arrGet s.heap q0 = some ys ∧
    (∀ j (hj : j < ys.length), Rout j s.heap ys[j]) ∧ J i s ∧
    (0 < L → M ≤ s.heap.length)
  have hP0 : P 0 { env := Ej L, out := s1.out, heap := s1.heap, frames := st.frames } := by
    refine ⟨by simp [L], hu1', hg, hRv, ?_, hMn⟩
    have := hJe _ _ (Ej L) (hJh _ _ t hJ0)
    rw [hH, ho] at *
    simpa using this
  obtain ⟨r, s', hr2, hcase2⟩ : ∃ r s', Wr = (r, s') ∧ ((r = .ok .nil ∧ P L s') ∨
      (∃ e, r = .error e ∧ ((∃ d w, e = .brkOut d w ∧ Q e s') ∨
        (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s' with env := E })))) := by
    rw [← hW]
    refine whileLoop_count_err P (P L) (fun e s => (∃ d w, e = .brkOut d w ∧ Q e s) ∨
      (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E })) ?_ c.fuel 0 _ (Nat.zero_le _)
      (by omega) hP0
    intro i s hi ⟨hes, hhs, hgs, hRs, hJs, hMs⟩
    have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    let c' : Ctx := { mode := c.mode, fuel := c.fuel, blk := some Y }
    have hl1 : ∀ s : St, lit 1 c' s = (.ok (.int 1), s) := fun s => lit_run (c := c') hf1
    refine ⟨.bool (decide (((L - i : Nat) : Int) > 0)), s, ?_, ?_, ?_⟩
    · simp [rubym, var, hes, hEj, binop, binopO, evalBinOp_gt]
    · intro hin
      refine ⟨by simp; omega, ?_⟩
      have hj1 : Fits c.mode (((L - i : Nat) : Int) - 1) := by
        have := hfits (L - i - 1) (by omega)
        rw [show ((L - i : Nat) : Int) - 1 = ((L - i - 1 : Nat) : Int) by omega]; exact this
      have hJ1 := hJe i s (Ej (L - i - 1)) hJs
      have hc : ((L - i : Nat) : Int) - 1 = ((L - i - 1 : Nat) : Int) := by omega
      have hneg : ¬ (((L - i - 1 : Nat) : Int) < 0) := by omega
      have hlt : L - i - 1 < ys.length := by omega
      have hbody : ∀ (o : Outcome Value), Y [ys[L - i - 1]'hlt]
          { env := Ej (L - i - 1), out := s.out, heap := s.heap, frames := s.frames } = o →
          (do
            let x ← var enumJ
            let x_1 ← lit 1
            let x ← binop BinOp.sub x x_1
            let _ ← assign enumJ x
            let __do_lift ← denoteArgs (table ms (k + 2)) [(Expr.var "%r").send "[]" [Expr.var enumJ]]
            yieldM __do_lift : RubyM Value) c' s = o := by
        intro o ho
        simp [rubym, var, hes, hEj, binop, binopO, evalBinOp_sub hj1, assign, hEjj, hl1, denoteArgs_cons, denoteArgs_nil,
          hEr, dispatch_array, arraySendO, hgs, hlt, arrIndex, normIndex, yieldM, yieldO, hc, c', hEm, denote]
        simp only [hneg, ite_false, Int.toNat_natCast]
        rw [ite_eq_left (by omega), List.getElem?_eq_getElem hlt, Option.getD_some]
        exact ho
      rcases hY i hin { env := Ej (L - i - 1), out := s.out, heap := s.heap, frames := s.frames } (ys[L - i - 1]'hlt)
          hJ1 hhs ⟨⟨hin, by rw [show ys.length - 1 - i = L - i - 1 by omega]; exact hRs _ hlt⟩, by rw [← hL]; exact arrGet_lt hgs,
            hMs (by omega)⟩ with
        ⟨v', s2, hy1, he2, hh2, hJ2⟩ | ⟨d, w, s2, hy1, -, hQ⟩ | ⟨cl, m, rv, s2, hy1, hQ⟩
      · left
        refine ⟨v', s2, hbody _ hy1, ?_, (hhs.trans hh2), (hh2.arrGet (by simp only [q0, hL]; exact hWL) hgs),
          fun j hj => hstab _ _ _ _ (hRs j hj) (hh2.mono fun j h => .inl (hWW j h)), hJ2,
          fun h => Nat.le_trans (hMs h) hh2.1⟩
        rw [he2]; simp only [Ej]; congr 3
      · right
        exact ⟨.brkOut d w, s2, hbody _ hy1, fun _ h => Error.noConfusion h, fun _ h => Error.noConfusion h,
          .inl ⟨d, w, rfl, by simpa using hQ s2.env⟩⟩
      · right
        exact ⟨.exc cl m rv, s2, hbody _ hy1, fun _ h => Error.noConfusion h, fun _ h => Error.noConfusion h,
          .inr ⟨cl, m, rv, rfl, hQ⟩⟩
    · intro hn
      subst hn
      exact ⟨by simp [L], by rw [hes], hhs, hgs, hRs, hJs, hMs⟩
  rw [hr2]
  rcases hcase2 with ⟨rfl, hes', hhs', -, -, hJn, -⟩ | ⟨e, rfl, ⟨d, w, rfl, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩⟩
  · refine ⟨.ok (.ref "Enumerator" a), { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hhs', hJe _ _ _ hJn⟩⟩
    simp [hes', Ej, hEs]
  · exact ⟨_, s', rfl, .inr ⟨_, rfl, hQ⟩⟩
  · exact ⟨_, s', rfl, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩

/-- **Enumerator の `reverse_each { ... }` の一般形**: ヒープの長さが `L` の状態から呼ぶと、集めた値の配列 `%r` を番地 `L` に作り、
中の `%each_pack` をヒープの長さ `L + 1` で呼ぶ。中の約束は、書き換えてよい番地 `Win`（利用者のブロックの `W` と `%r` の番地 `L` を含む）と
値の関係 `Rin` つきで受け取る。利用者のブロックが番地 `L` を書き換えなければ（`hWL`）、中が渡した `n` 個の値を後ろから渡す。
渡す値について言えるのは、`Rin` から従い、`Win` の番地の書き換えとヒープの末尾への追加で崩れない関係 `Rout` である
（`hstab`。中の値が `with_index` の組のようにヒープの配列なら、その配列の中身を言う関係にできる）。利用者のブロックは成功して進むか、`break` か例外で抜けてよい（中の `%each_pack` に渡すのは値を集めるだけのブロック
なので、中の約束は `ChunkStopsW` でよい）。値を渡すときのヒープは `L` より長い（`%r` がある）。中の `%each_pack` がさらに `reverse_each` の Enumerator のときは、
中の `%r`（番地 `L + 1`）を `Win` から除けばよい。

中の `%each_pack` が値を渡すときのヒープがいつも `M` 以上の長さなら（`hM`）、外へ値を渡すときのヒープも `M` 以上の長さになる
（値を渡すのは中が全部渡し終えたあとで、ヒープは縮まないため）。`reverse_each` を何段も重ねたとき、それぞれの段が値を集める配列が
ヒープに並んでいることを外の段へ伝えるのに使う。 -/
theorem enumr_reverse_each_stopsGH {W Win : Nat → Prop} {Rin Rout : Nat → Heap → Value → Prop} {ms : Methods}
    {k a L M n : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Enumerator#reverse_each&") (hfuel : n < c.fuel)
    (hmode : c.mode = .cruby ∨ n < 9223372036854775807)
    (hWL : ¬ W L) (hWin : ∀ j, Win j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Win j) (hfirst : Win L)
    (hRin : ∀ i H v, Rin i H v → Rout i H v) (hstab : ∀ i H H' v, Rout i H v → HeapUpd Win H H' → Rout i H' v)
    (hM : ∀ i H v, Rin i H v → M ≤ H.length)
    (hin : ChunkStopsW Win
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L + 1) h n Rin) :
    ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h n
      (fun i H v => revR n Rout i H v ∧ L < H.length ∧ M ≤ H.length) :=
  enumr_reverse_each_stopsGHT (T := fun _ => False) hms hfuel hmode hWL hWin hWW hfirst (fun _ h => h.elim) (fun _ h => h.elim) hRin
    (fun i H H' v hr hu => hstab i H H' v hr (hu.mono fun _ h => h.elim id False.elim)) hM (chunkStopsWT_of_W hin)

/-- **Enumerator の `reverse_each { ... }` の一般形（値が決まった列のとき）**: `enumr_reverse_each_stopsGH` の、中の値が決まった列
`ys` の場合。受け手の値の列 `ys` を後ろから渡す。 -/
theorem enumr_reverse_each_stopsGEM {W Win : Nat → Prop} {Rin : Nat → Heap → Value → Prop} {ms : Methods} {k a L M : Nat}
    {c : Ctx} {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#reverse_each&") (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hWL : ¬ W L) (hWin : ∀ j, Win j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Win j) (hfirst : Win L)
    (hRin : ∀ i H v, Rin i H v → seqR ys i H v) (hM : ∀ i H v, Rin i H v → M ≤ H.length)
    (hin : ChunkStopsW Win
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L + 1) h ys.length Rin) :
    ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h ys.length
      (fun i H v => seqR ys.reverse i H v ∧ L < H.length ∧ M ≤ H.length) :=
  chunkStopsE_weakenR (fun _ _ _ h => ⟨revR_seqR h.1, h.2⟩)
    (enumr_reverse_each_stopsGH (Rout := seqR ys) hms hfuel hmode hWL hWin hWW hfirst hRin (fun _ _ _ _ h _ => h) hM hin)

/-- **Enumerator の `reverse_each { ... }` の一般形（例外で抜けてよい形）**: `enumr_reverse_each_stopsGEM` の、値を渡すときの
ヒープの長さの下限 `M` を言わない形（`M = 0` の系）。 -/
theorem enumr_reverse_each_stopsGE {W Win : Nat → Prop} {Rin : Nat → Heap → Value → Prop} {ms : Methods} {k a L : Nat} {c : Ctx}
    {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#reverse_each&") (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hWL : ¬ W L) (hWin : ∀ j, Win j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Win j) (hfirst : Win L)
    (hRin : ∀ i H v, Rin i H v → seqR ys i H v)
    (hin : ChunkStopsW Win
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L + 1) h ys.length Rin) :
    ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h ys.length
      (fun i H v => seqR ys.reverse i H v ∧ L < H.length) :=
  chunkStopsE_weakenR (fun _ _ _ h => ⟨h.1, h.2.1⟩)
    (enumr_reverse_each_stopsGEM (M := 0) hms hfuel hmode hWL hWin hWW hfirst hRin (fun _ _ _ _ => Nat.zero_le _) hin)

/-- **Enumerator の `reverse_each { ... }` の一般形（`break` だけで抜ける形）**: `enumr_reverse_each_stopsGE` の系。 -/
theorem enumr_reverse_each_stopsG {W Win : Nat → Prop} {Rin : Nat → Heap → Value → Prop} {ms : Methods} {k a L : Nat} {c : Ctx}
    {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#reverse_each&") (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hWL : ¬ W L) (hWin : ∀ j, Win j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Win j) (hfirst : Win L)
    (hRin : ∀ i H v, Rin i H v → seqR ys i H v)
    (hin : ChunkStopsW Win
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L + 1) h ys.length Rin) :
    ChunkStopsW W (fun y s => table ms (k + 3) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h ys.length
      (fun i H v => seqR ys.reverse i H v ∧ L < H.length) :=
  chunkStopsW_of_chunkStopsE (enumr_reverse_each_stopsGE hms hfuel hmode hWL hWin hWW hfirst hRin hin)

/-- **Enumerator の `reverse_each { ... }`（呼び出しの時点のヒープの長さ `L` ごとの形）**: 一般形 `enumr_reverse_each_stopsG` の、
中の `%each_pack` のブロックが呼び出しより後ろの番地をどれでも書き換えてよい形。`reverse_each` を包む Enumerator（`each_slice` など）は、
自分の作業用の配列を書き換えるブロックを渡すので、`W` に後ろの番地を含めてよいこの形が要る。 -/
theorem enumr_reverse_each_stopsL {W : Nat → Prop} {ms : Methods} {k a L : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#reverse_each&") (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hWL : ¬ W L)
    (hin : PackStopsW (fun j => W j ∨ h.length ≤ j)
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      h ys.length (seqR ys)) :
    ChunkStopsW W (fun y s => table ms (k + 3) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h ys.length
      (fun i H v => seqR ys.reverse i H v ∧ L < H.length) := by
  intro Y st J Q hL hst
  exact enumr_reverse_each_stopsG hms hfuel hmode hWL (fun _ h => h) (fun _ h => .inl h) (.inr (hL ▸ hst.1))
    (fun _ _ _ h => h) (fun y s J Q _ => hin y s J Q) Y st J Q hL hst

theorem enumr_reverse_each_stopsW {W : Nat → Prop} {ms : Methods} {k a : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#reverse_each&") (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hin : PackStopsW (fun j => W j ∨ h.length ≤ j)
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      h ys.length (seqR ys)) :
    PackStopsW W (fun y s => table ms (k + 3) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) h ys.length (seqR ys.reverse) := by
  intro Y st J Q hst hJe hJh hJ0 hY
  exact enumr_reverse_each_stopsL hms hfuel hmode (hWt _ hst.1) hin Y st J Q rfl hst hJe hJh hJ0
    (fun i hi s v hJ hu hR => hY i hi s v hJ hu hR.1)

/-! ## Enumerator を受け手にした `reverse_each` の Enumerator の `%each_pack` -/

/-- 番地 `b` の Enumerator が、Enumerator（番地 `a`）の `reverse_each` を覚えていれば、その `%each_pack` は、受けた値をそのまま
`yield` するブロックをつけて `a` の `reverse_each` を呼ぶ。 -/
theorem enumr_rev_enumr_pack_unfold {ms : Methods} {k a b : Nat} {fs : List (String × Value)}
    {c : Ctx} {Y : Blk} {st : St} (hms0 : NoDef ms "Enumerator#%each_pack&") (hf : fieldsGet st.heap b = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a) (hmeth : Env.lookup fs enumrMeth = .sym "reverse_each") :
    table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some Y } st =
      blockCallEnd st.env (callBlockO (table ms (k + 3) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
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
  have hcs : caseSelect c.mode (Value.sym "reverse_each") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 23 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 23 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[23]'_ = _ from enumrCallE_reverse_each]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  rfl

/-- **Enumerator を受け手にした `reverse_each` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が Enumerator（番地 `a`）の
`reverse_each` を覚えていて、`a` の `%each_pack` が値の列 `ys` を順に渡すなら（ブロックが呼び出しの後ろの番地を書き換えてよい形）、
`b` の `%each_pack` は `ys` を後ろから順に渡す。 -/
theorem enumr_rev_enumr_packStopsW {W : Nat → Prop} {ms : Methods} {k a b : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Enumerator#reverse_each&") (hbW : ¬ W b)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "reverse_each")
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hin : PackStopsW (fun j => W j ∨ h.length ≤ j)
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      h ys.length (seqR ys)) :
    PackStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some y } s)
      h ys.length (seqR ys.reverse) :=
  packStopsW_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) (enumr_reverse_each_stopsW hms1 hfuel hmode hWt hin)
    (fun Y st hst => enumr_rev_enumr_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-! ## ブロックなしの `e.reverse_each` -/

theorem builtinEnumTarget_enumrRevNB :
    builtinEnumTarget? "Enumerator#reverse_each" = some (enumMethod "Enumerator" "reverse_each" [] [] enumrRevBody, false) := by
  kernel_rfl

/-- **ブロックなしの `e.reverse_each`**（`e` は Enumerator）は、ヒープの末尾に、受け手 `e` と `reverse_each` を覚えた Enumerator を作る。 -/
theorem enumr_reverse_each_enumr {ms : Methods} {k b : Nat} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hr : NoDef ms "Enumerator#reverse_each") :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Enumerator" b) "reverse_each" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .ref "Enumerator" b ∧
      Env.lookup fs enumrMeth = .sym "reverse_each" ∧ Env.lookup fs enumrArg = .nil ∧
      Env.lookup fs enumrPos = .nil ∧ Env.lookup fs enumrDone = .nil ∧ Env.lookup fs enumrHasPeek = .nil := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hpr : enumrRevBody.hasProcRet = false := by decide
  rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
  rw [table_succ]
  simp [methodKey, invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrRevNB, invokeBuiltinO, invokeDefO, enumMethod]
  simp only [hpr, withHomeO_false]
  simp [enumrRevBody, enumrNewE, denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey,
    denoteArgs_cons, denoteArgs_nil, newObj, ctorName, methodKey, symLit, Env.lookup]
  simp only [table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup, catchRetO,
    enumrPos, enumrDone, enumrHasPeek]

/-! ## `n.times.reverse_each` の `next` -/

/-- `n.times.reverse_each` の Enumerator（番地 `b`）の `%each_pack` と `%next_ok` は、`next`・`peek` の前提（深さ 2）を満たす。 -/
theorem times_rev_src {ms : Methods} {a b : Nat} {N : Int} {fsa : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#reverse_each&") (hms2 : NoDef ms "Enumerator#%restartable")
    (hO : EnumObj h b (.ref "Enumerator" a) (.sym "reverse_each") .nil)
    (hfa : fieldsGet h a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N) (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hfuel : (timesVals N).length < c.fuel)
    (hmode : c.mode = .cruby ∨ (timesVals N).length < 9223372036854775807) :
    PackSeqR ms c h b 2 (timesVals N).length (seqR (timesVals N).reverse) ∧ NextOkNilD ms h b 2 := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := hO
  have hal : a < h.length := fieldsGet_lt hfa
  refine ⟨packSeqR_of_stopsW (fun k => ?_), ?_⟩
  · exact enumr_rev_enumr_packStopsW (k := k) (hms _ (by decide)) hms1 (fun h => h) (fun _ _ h => h) hf hrecv hmeth
      hfuel hmode (times_packStopsW hms (fun h => h.elim id (by omega)) hfa hra hma hfuel)
  · exact chain_nextOkNil (.inr (.inr rfl)) hms hf hrecv hmeth
      (nextOkNilD_mono (nextOkNilD_of (plain_nextOkNil hms hfa hra rfl rfl rfl rfl)) 1)
      (fun k c st hst => restartable_int (k := k + 1) hms2 (hst ▸ hfa) hra)


/-- **`n.times.reverse_each` の `next`**: 番地 `b` の Enumerator が `n.times` の Enumerator（番地 `a`）の `reverse_each` を覚え、
次に返す位置が `i`（`peek` で覚えた値がない）で、`i < n` なら、`next` は `n - 1 - i` を返し、位置を `i + 1` に進める
（ほかの番地は、末尾に足すほかは変えない）。 -/
theorem times_rev_next {ms : Methods} {k a b i : Nat} {N : Int} {fsa : List (String × Value)} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#reverse_each&") (hms2 : NoDef ms "Enumerator#%restartable")
    (hE : EnumSt st.heap b (.ref "Enumerator" a) (.sym "reverse_each") .nil i none)
    (hfa : fieldsGet st.heap a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N)
    (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hil : i < N.toNat) (hfuel : N.toNat < c.fuel) (hmode : c.mode = .cruby ∨ N.toNat < 9223372036854775807) :
    ∃ t st', table ms (k + 5) "Enumerator#next" [.ref "Enumerator" b] c st = (.ok (.int ((N.toNat - 1 - i : Nat) : Int)), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumSt st'.heap b (.ref "Enumerator" a) (.sym "reverse_each") .nil (i + 1) none ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ p, p ≠ b → st'.heap[p]? = (st.heap ++ t)[p]? := by
  obtain ⟨hpack, hok⟩ := times_rev_src hms hms1 hms2 hE.obj hfa hra hma (by simpa using hfuel) (by simpa using hmode)
  obtain ⟨v, t, st', h1, ⟨hi2, rfl⟩, rest⟩ := enum_next_r (k := k) hms hE hpack hok (by simpa using hil)
    (by simpa using hmode)
  refine ⟨t, st', ?_, rest⟩
  rw [h1]
  simp [timesVals, List.getElem_reverse]

/-- **最後まで回った `n.times.reverse_each` の `next`**: 位置 `i` が `n` 以上なら、`next` は StopIteration を起こし、終わった印を立てる。 -/
theorem times_rev_next_end {ms : Methods} {k a b i : Nat} {N : Int} {fsa : List (String × Value)} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#reverse_each&") (hms2 : NoDef ms "Enumerator#%restartable")
    (hE : EnumSt st.heap b (.ref "Enumerator" a) (.sym "reverse_each") .nil i none)
    (hfa : fieldsGet st.heap a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N)
    (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hil : N.toNat ≤ i) (hfuel : N.toNat < c.fuel) (hmode : c.mode = .cruby ∨ N.toNat < 9223372036854775807) :
    ∃ t res st', table ms (k + 5) "Enumerator#next" [.ref "Enumerator" b] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumDone st'.heap b (.ref "Enumerator" a) (.sym "reverse_each") .nil ∧ enumResultOf st'.heap b = res ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ p, p ≠ b → st'.heap[p]? = (st.heap ++ t)[p]? := by
  obtain ⟨hpack, hok⟩ := times_rev_src hms hms1 hms2 hE.obj hfa hra hma (by simpa using hfuel) (by simpa using hmode)
  exact enum_next_end_r (k := k) hms hE hpack hok (by simpa using hil) (by simpa using hmode)

end SpinelSem
