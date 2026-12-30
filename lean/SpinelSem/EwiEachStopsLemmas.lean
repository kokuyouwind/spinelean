import SpinelSem.EnumrCallLemmas
import SpinelSem.EwiEnumLemmas
import SpinelSem.ChunkEachLemmas

/-!
# ブロックなしの `each_with_index` の Enumerator の `each`（途中で抜けてよい形）

docs/decisions/2026-12-08-ewi-each-stops.md。配列・Range の `xs.each_with_index`（ブロックなし）が作る Enumerator の
`each { |x, i| ... }` は、覚えたメソッド `each_with_index` を、受けた2つの値をそのまま `yield` するブロックをつけて呼ぶ
（`enumrCallE false`）。`%each_pack`（`arr_ewi_packSeqR`）と違って組の配列は作らず、利用者のブロックは要素と添字の2つを受ける。

- `ewiFwd`・`ewiFwd_pre`: `each` が `each_with_index` に渡すブロック（2つの値をそのまま `yield` する）と、その1回ぶん
- `ewi_each_stopsE`: **`each_with_index` の Enumerator の `each` の一般の仕様**。受け手の `each_with_index` が `i` 回目に
  値の列 `ys` の `i` 番目を読むなら、利用者のブロックは `ys[i]` と添字 `i` を受け、成功して進むか、`break` か例外で抜けてよい
  （`ChunkStopsE` と同じ形の結論）
- `arr_ewi_each_stopsE`・`range_ewi_each_stopsE`: 受け手が配列・Range の場合
-/

namespace SpinelSem

/-- `Enumerator#each` が覚えたメソッド `each_with_index` に渡すブロック（受けた2つの値をそのまま `yield` する）。 -/
def ewiFwd (ms : Methods) (k : Nat) (c : Ctx) (y : Blk) : List Value → St → Outcome Value := fun ws s =>
  (blockM [enumX, enumY] [enumX, enumY]
    (do let l ← denoteArgs (table ms k) [Expr.var enumX, Expr.var enumY]; yieldM l)).run ws
    { mode := c.mode, fuel := c.fuel, blk := some y } s

/-- `ewiFwd` の1回: 2つの値を `%x`・`%y` に置いて、そのまま利用者のブロック `y` に渡す。 -/
theorem ewiFwd_pre {ms : Methods} {k : Nat} {c : Ctx} {y : Blk} {x : Value} {i : Nat} {s : St} {P : Env}
    (hes : s.env = P) (hmk : List.lookup blockMarker P = some (.bool true)) :
    ewiFwd ms k c y [x, .int i] s =
      excO (fun s1 => { s1 with env := restoreVars P [enumX, enumY] s1.env })
        (handleO (y [x, .int i] { s with env := (P.set enumX x).set enumY (.int i) })
          (fun v s1 => (.ok v, { s1 with env := restoreVars P [enumX, enumY] s1.env }))
          (fun v s1 => (.error (.brk v), { s1 with env := restoreVars P [enumX, enumY] s1.env }))) := by
  have hb1 : List.lookup blockMarker ((P.set enumX x).set enumY (Value.int i)) = some (.bool true) := by
    simp [lookup_set_ite, blockMarker, enumX, enumY]; simpa [blockMarker] using hmk
  have hx1 : ((P.set enumX x).set enumY (Value.int i)).lookup enumX = x := by
    rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self]
  simp [ewiFwd, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
    yieldM, yieldO, hb1, hx1, Env.lookup_set_self]

/-- **`each_with_index` の Enumerator の `each` の一般の仕様（例外で抜けてよい形）**: 番地 `a` の Enumerator が受け手 `rv` の
`each_with_index` を覚えていて、`rv` のブロックつきの `each_with_index` が `i` 回目に（ブロックが書き換えてよい番地 `W` の外の
ヒープから）値の列 `ys` の `i` 番目を読むなら、`each { |x, i| ... }` は `ys[i]` と添字 `i` を利用者のブロックに渡す。ブロックは
成功して進むか、`break` か例外で抜けてよい。 -/
theorem ewi_each_stopsE {W : Nat → Prop} {ms : Methods} {k a : Nat} {rv g : Value} {ys : List Value} {c : Ctx} {h : Heap}
    {nxt : Nat → St → Option Value}
    (hms : NoDef ms "Enumerator#each&")
    (hsb : ∀ (call : Callee) (blk : Block) (c' : Ctx) (s : St), sendBlock call rv "each_with_index" [] blk c' s =
      blockSendO c'.mode (fun ws s => blk.run ws c' s) c'.fuel rv "each_with_index" [] s)
    (hidx : ∀ (blk : List Value → St → Outcome Value) (s : St),
      blockSendO c.mode blk c.fuel rv "each_with_index" [] s = eachIdxO blk nxt c.fuel rv s)
    (hnx : ∀ i s, HeapUpd W h s.heap → nxt i s = ys[i]?) (hfuel : ys.length < c.fuel)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hO : EnumObj st.heap a rv (.sym "each_with_index") g) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJ0 : J 0 st)
    (hY : ∀ i (hi : i < ys.length) s, J i s → HeapUpd W h s.heap →
      (∃ v' s', Y [ys[i], .int i] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [ys[i], .int i] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [ys[i], .int i] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 1) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J ys.length s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := hO
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEach]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE false) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs : caseSelect c.mode (Value.sym "each_with_index") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 9 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE false)) _ 9 (by decide)]
  have han : ("each_with_index" = aseqName) = False := by simp [aseqName]
  rw [show (enumrKinds.map (enumrCallE false))[9]'_ = _ from enumrCallE_each_with_index_self]
  simp [han, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, denoteArgs_nil,
    List.lookup]
  rw [hsb]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  have hblk : (fun ws s =>
      (blockM [enumX, enumY] [enumX, enumY] (do
        let l ← denoteArgs (table ms k) [Expr.var enumX, Expr.var enumY]; yieldM l)).run ws
        { mode := c.mode, fuel := c.fuel, blk := some Y } s) = ewiFwd ms k c Y := rfl
  simp only [hblk, hidx]
  let I : Nat → St → Prop := fun i s => J i s ∧ HeapUpd W h s.heap ∧ s.env = P0
  let Q' : Error → St → Prop := fun e s =>
    (∃ d w, e = .brkOut d w ∧ ∀ E : Env, Q e { s with env := E }) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E })
  have hmk : List.lookup blockMarker P0 = some (.bool true) := rfl
  have hnx' : ∀ i s, I i s → nxt i s = ys[i]? := fun i s ⟨_, hu, _⟩ => hnx i s hu
  have hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', ewiFwd ms k c Y [ys[i], .int i] s = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ e s', ewiFwd ms k c Y [ys[i], .int i] s = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨hJs, hu, hes⟩
    let Sy : St := { s with env := (P0.set enumX ys[i]).set enumY (.int i) }
    rcases hY i hi Sy (hJe i _ _ hJs) hu with
      ⟨v, s1, hy1, he1, hu1, hJ1⟩ | ⟨d, w, s1, hy1, -, hQ⟩ | ⟨cl, m, rv, s1, hy1, hQ⟩
    · left
      refine ⟨v, { s1 with env := restoreVars P0 [enumX, enumY] s1.env }, by rw [ewiFwd_pre hes hmk, hy1]; rfl, hJe _ _ _ hJ1, hu.trans hu1, ?_⟩
      show restoreVars P0 [enumX, enumY] s1.env = P0
      rw [he1]; simp [P0, Sy, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      exact ⟨_, { s1 with env := restoreVars P0 [enumX, enumY] s1.env }, by rw [ewiFwd_pre hes hmk, hy1]; rfl, .inl ⟨d, w, rfl, fun E => by simpa using hQ E⟩⟩
    · right
      exact ⟨_, { s1 with env := restoreVars P0 [enumX, enumY] s1.env }, by rw [ewiFwd_pre hes hmk, hy1]; rfl, .inr ⟨cl, m, rv, rfl, fun E => by simpa using hQ E⟩⟩
  rcases blockLoop_idx_stops I Q' hnx' hstep c.fuel 0 { env := P0, out := st.out, heap := st.heap, frames := st.frames }
      (by omega) (by omega) (show I 0 _ from ⟨hJe 0 st P0 hJ0, hst, rfl⟩) with
    ⟨ws, s', hl, hJ', hu', -⟩ | ⟨e, s', hl, hQ'⟩
  · refine ⟨.ok rv, { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hu', hJe _ _ _ hJ'⟩⟩
    simp only [P0] at hl; simp only [eachIdxO, hl]; rfl
  · rcases hQ' with ⟨d, w, rfl, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
    · refine ⟨_, s', ?_, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩
      simp only [P0] at hl; simp only [eachIdxO, hl]; rfl
    · refine ⟨_, s', ?_, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩
      simp only [P0] at hl; simp only [eachIdxO, hl]; rfl

/-- **配列の `each_with_index` の Enumerator の `each`**: 番地 `a` の Enumerator が番地 `b` の配列 `ys` の `each_with_index` を
覚えていれば、`xs.each_with_index.each { |x, i| ... }` は `ys[i]` と添字 `i` をブロックに渡す。ブロックは配列 `b` を書き換えない。 -/
theorem arr_ewi_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b : Nat} {g : Value} {ys : List Value} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Enumerator#each&") (hbW : ¬ W b) (hb : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hO : EnumObj st.heap a (.ref "Array" b) (.sym "each_with_index") g) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJ0 : J 0 st)
    (hY : ∀ i (hi : i < ys.length) s, J i s → HeapUpd W h s.heap →
      (∃ v' s', Y [ys[i], .int i] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [ys[i], .int i] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [ys[i], .int i] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 1) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J ys.length s') ∨ (∃ e, r = .error e ∧ Q e s')) :=
  ewi_each_stopsE (nxt := arrNext b) hms (fun call blk c' s => sendBlock_array call b _ [] blk c' s) (fun _ _ => rfl)
    (fun i s hu => by simp [arrNext, hu.arrGet hbW hb]) hfuel Y st J Q hO hst hJe hJ0 hY

/-- **Range の `each_with_index` の Enumerator の `each`**: 番地 `a` の Enumerator が Range `lo..up`（`x` なら `lo...up`）の
`each_with_index` を覚えていれば、`(lo..up).each_with_index.each { |x, i| ... }` は `lo + i` と添字 `i` をブロックに渡す。 -/
theorem range_ewi_each_stopsE {W : Nat → Prop} {ms : Methods} {k a : Nat} {g : Value} {lo up : Int} {x : Bool} {c : Ctx}
    {h : Heap} (hms : NoDef ms "Enumerator#each&") (hfuel : rangeLen lo up x < c.fuel)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hO : EnumObj st.heap a (.range lo up x) (.sym "each_with_index") g) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJ0 : J 0 st)
    (hY : ∀ i (hi : i < (rangeVals lo up x).length) s, J i s → HeapUpd W h s.heap →
      (∃ v' s', Y [(rangeVals lo up x)[i], .int i] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [(rangeVals lo up x)[i], .int i] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [(rangeVals lo up x)[i], .int i] s = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 1) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J (rangeVals lo up x).length s') ∨
        (∃ e, r = .error e ∧ Q e s')) :=
  ewi_each_stopsE (nxt := rangeNext lo up x) hms (fun call blk c' s => sendBlock_range call lo up x _ [] blk)
    (fun _ _ => rfl) (fun i s _ => rangeNext_eq lo up x i s) (by simpa using hfuel) Y st J Q hO hst hJe hJ0 hY

end SpinelSem
