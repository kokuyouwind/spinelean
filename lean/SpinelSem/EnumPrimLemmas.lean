import SpinelSem.EnumrCallLemmas
import SpinelSem.BlockBuiltinLemmas
import SpinelSem.BuiltinLemmas
import SpinelSem.EnumPeekLemmas

/-!
# Integer・String の Enumerator の `next`・`peek`・`rewind`

docs/decisions/2026-12-03-enumerator-int-str.md。一般の仕様（`enum_next`・`enum_peek`・`enum_rewind` など）は、
`%each_pack` が値の列を順に渡すこと（`PackSeq`）と `%next_ok` が nil を返すこと（`NextOkNil`）を前提にしている。
ここでは Integer の `times`・`upto`・`downto` と String の `each_char` の Enumerator がその前提を満たすことを示す。

- `blockLoop_seq_stops`: 繰り返しの `i` 回目が値の列の `i` 番目なら、途中で止まりうる繰り返しの不変条件が使える（Range の
  `blockLoop_range_stops` を一般にしたもの）
- `seq_enum_pack_stops`: 覚えたメソッド（`enumrKinds` の `j` 番目）の呼び出しが値の列を渡す組み込みの繰り返しなら、
  `%each_pack` もその列を渡す（覚えたメソッドごとの違いは、`case` の何番目か（`hcs`）と、本体が `blockLoop` になること（`hrun`）だけ）
- 値の列: `times` は `0, 1, ..., n-1`（`timesVals`）、`upto` は `n, n+1, ..., m`（`rangeVals`）、`downto` は `n, n-1, ..., m`（`downVals`）、
  `each_char` は1文字の String の列（`charVals`）
- `plain_nextOkNil`: レシーバが Enumerator・Hash・配列・StringIO でなければ `%next_ok` は nil
- `times_enumr`・`upto_enumr`・`downto_enumr`・`each_char_enumr`: ブロックなしの呼び出しが位置 0 の Enumerator を作る
- `times_enum_src` など: Enumerator の状態 `EnumObj` から一般の仕様の前提が出る
-/

namespace SpinelSem


/-- 繰り返しの `i` 回目が値の列 `ys` の `i` 番目なら、途中で止まりうる繰り返しの不変条件が使える。 -/
theorem blockLoop_seq_stops {blk : List Value → St → Outcome Value} {nxt : Nat → St → Option Value} {ys : List Value}
    (hnx : ∀ i s, nxt i s = ys[i]?) (I : Nat → St → Prop) (Q : Error → St → Prop)
    (hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', blk [ys[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [ys[i]] s = (.error e, s') ∧ Q e s')) :
    ∀ n i s, ys.length - i < n → i ≤ ys.length → I i s →
      (∃ ws s', blockLoop blk nxt i n s = (.ok ws, s') ∧ I ys.length s') ∨
      (∃ e s', blockLoop blk nxt i n s = (.error e, s') ∧ Q e s') := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    by_cases hlt : i < ys.length
    · have hx : nxt i s = some ys[i] := by rw [hnx]; simp [hlt]
      rcases hstep i hlt s hI with ⟨v, s1, h1, hI1⟩ | ⟨e, s1, h1, hQ⟩
      · rcases ih (i + 1) s1 (by omega) (by omega) hI1 with ⟨ws, s2, h2, hI2⟩ | ⟨e, s2, h2, hQ⟩
        · exact .inl ⟨v :: ws, s2, by simp [blockLoop, hx, h1, h2], hI2⟩
        · exact .inr ⟨e, s2, by simp [blockLoop, hx, h1, h2], hQ⟩
      · exact .inr ⟨e, s1, by simp [blockLoop, hx, h1], hQ⟩
    · have hi' : i = ys.length := by omega
      subst hi'
      have hx : nxt ys.length s = none := by rw [hnx]; simp
      exact .inl ⟨[], s, by simp [blockLoop, hx], hI⟩

/-- `n.times` が渡す値の列。 -/
def timesVals (n : Int) : List Value := (List.range n.toNat).map (fun i : Nat => .int (i : Int))

@[simp] theorem timesVals_length (n : Int) : (timesVals n).length = n.toNat := by simp [timesVals]

@[simp] theorem timesVals_getElem (n : Int) (i : Nat) (hi : i < (timesVals n).length) : (timesVals n)[i] = .int i := by
  simp [timesVals]

theorem timesNext_eq (n : Int) (i : Nat) (s : St) : timesNext n i s = (timesVals n)[i]? := by
  simp only [timesNext, timesVals, List.getElem?_map]
  by_cases h : (i : Int) < n
  · simp [h, show i < n.toNat by omega]
  · simp [h, show ¬ i < n.toNat by omega]

theorem pickM_denoteList_append (call : Callee) (L rest : List Expr) (j : Nat) (hj : j < L.length) :
    pickM (denoteList call (L ++ rest)) j = denote call L[j] := by
  induction L generalizing j with
  | nil => simp at hj
  | cons e L ih =>
    cases j with
    | zero => simp [denoteList, pickM]
    | succ j => simp [denoteList, pickM, ih j (by simpa using hj)]

/-- `%each_pack` が覚えたメソッドに渡すブロック（受けた値をそのまま `yield` する）。 -/
def packBlk (ms : Methods) (k : Nat) (c : Ctx) (y : Blk) : List Value → St → Outcome Value := fun ws s =>
  (blockM [enumX] [enumX, enumY] (do let l ← denoteArgs (table ms (k + 1)) [Expr.var enumX]; yieldM l)).run ws
    { mode := c.mode, fuel := c.fuel, blk := some y } s

/-- **`%each_pack` の一般の形**: 覚えたメソッド（`enumrKinds` の `j` 番目、値を1つ渡すもの）の呼び出しが、値の列 `ys` を順に渡す
組み込みの繰り返し（`blockLoop`）なら、`%each_pack` は `ys` を順にブロックに渡す。 -/
theorem seq_enum_pack_stops {ms : Methods} {k a j : Nat} {f : String} {fs : List (String × Value)} {c : Ctx} {v : Value}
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
    (hy : ∀ i (hi : i < ys.length) s, J i s → s.heap = st.heap →
      (∃ v' s', y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.heap = s.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [ys[i]] s = (.error (.brkOut d w), s') ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E })) :
    ∃ r s', table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ s'.heap = st.heap ∧ J ys.length s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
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
  let I : Nat → St → Prop := fun i s => J i s ∧ s.heap = st.heap ∧ s.env = P0
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ Q e s
  have hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', blk [ys[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [ys[i]] s = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨hJs, hhs, hes⟩
    have hJ1 := hJ i s (P0.set enumX ys[i]) hJs
    have hmk : List.lookup blockMarker (P0.set enumX ys[i]) = some (.bool true) := by
      simp [P0, Env.set, List.lookup, blockMarker, enumX]
    rcases hy i hi _ hJ1 hhs with ⟨v, s', h1, he1, hh1, hJ2⟩ | ⟨d, w, s', h1, hQ⟩
    · left
      refine ⟨v, { s' with env := P0 }, ?_, hJ _ _ _ hJ2, by simp [hh1, hhs], rfl⟩
      simp [blk, packBlk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, h1, Env.lookup_set_self]
      rw [he1]; simp [P0, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      refine ⟨_, { s' with env := restoreVars s.env [enumX, enumY] s'.env }, ?_, d, w, rfl, hQ _⟩
      simp [blk, packBlk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, h1, Env.lookup_set_self]
  rcases blockLoop_seq_stops hnx I Q' hstep c.fuel 0 { env := P0, out := st.out, heap := st.heap, frames := st.frames }
      (by omega) (by omega) (show I 0 _ from ⟨hJ 0 st P0 h0, rfl, rfl⟩) with
    ⟨ws, s', h, hJ', hh', -⟩ | ⟨e, s', h, d, w, rfl, hQ⟩
  · refine ⟨.ok v, { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hh', ?_⟩⟩
    · simp only [blk, P0] at h; simp only [h, catchBrkO]; rfl
    · simpa using hJ _ _ st.env hJ'
  · refine ⟨_, _, ?_, .inr ⟨_, rfl, hQ⟩⟩
    simp only [blk, P0] at h; simp only [h]; rfl

theorem times_packSeq {ms : Methods} {a : Nat} {n : Int} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .int n)
    (hmeth : Env.lookup fs enumrMeth = .sym "times") (hfuel : (timesVals n).length < c.fuel) :
    PackSeq ms c h a (timesVals n) := by
  intro k y st J Q hh hJ h0 hy
  subst hh
  refine seq_enum_pack_stops (j := 13) (nxt := timesNext n) (v := .int n) hms y st J Q hf hmeth (by decide)
    (by cases c.mode <;> rfl) ?_ (timesNext_eq n) hfuel hJ h0 hy
  intro y'
  rw [show (enumrKinds.map (enumrCallE true))[13]'_ = _ from enumrCallE_times]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, denoteArgs_nil, List.lookup]
  rfl

theorem rangeNext_eq (a b : Int) (x : Bool) (i : Nat) (s : St) : rangeNext a b x i s = (rangeVals a b x)[i]? := by
  by_cases h : i < rangeLen a b x
  · rw [rangeNext_lt h]; simp [rangeVals, h]
  · rw [rangeNext_ge (by omega)]; simp [rangeVals, h]

/-- `n.upto(m)` の Enumerator の `%each_pack` は `n, n+1, ..., m` を渡す。 -/
theorem upto_packSeq {ms : Methods} {a : Nat} {n m : Int} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .int n)
    (hmeth : Env.lookup fs enumrMeth = .sym "upto") (harg : Env.lookup fs enumrArg = .int m)
    (hfuel : rangeLen n m false < c.fuel) :
    PackSeq ms c h a (rangeVals n m false) := by
  intro k y st J Q hh hJ h0 hy
  subst hh
  refine seq_enum_pack_stops (j := 14) (nxt := rangeNext n m false) (v := .int n) hms y st J Q hf hmeth (by decide)
    (by cases c.mode <;> rfl) ?_ (rangeNext_eq n m false) (by simpa using hfuel) hJ h0 hy
  intro y'
  rw [show (enumrKinds.map (enumrCallE true))[14]'_ = _ from enumrCallE_upto]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg, denoteArgs_nil,
    denoteArgs_cons, List.lookup]
  rfl

/-- `n.downto(m)` が渡す値の列。 -/
def downVals (n m : Int) : List Value := (List.range (downLen n m)).map (fun i : Nat => .int (n - (i : Int)))

@[simp] theorem downVals_length (n m : Int) : (downVals n m).length = downLen n m := by simp [downVals]

@[simp] theorem downVals_getElem (n m : Int) (i : Nat) (hi : i < (downVals n m).length) : (downVals n m)[i] = .int (n - i) := by
  simp [downVals]

theorem downNext_eq (n m : Int) (i : Nat) (s : St) : downNext n m i s = (downVals n m)[i]? := by
  by_cases h : i < downLen n m
  · rw [downNext_lt h]; simp [downVals, h]
  · rw [downNext_ge (by omega)]; simp [downVals, h]

/-- `n.downto(m)` の Enumerator の `%each_pack` は `n, n-1, ..., m` を渡す。 -/
theorem downto_packSeq {ms : Methods} {a : Nat} {n m : Int} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .int n)
    (hmeth : Env.lookup fs enumrMeth = .sym "downto") (harg : Env.lookup fs enumrArg = .int m)
    (hfuel : downLen n m < c.fuel) :
    PackSeq ms c h a (downVals n m) := by
  intro k y st J Q hh hJ h0 hy
  subst hh
  refine seq_enum_pack_stops (j := 15) (nxt := downNext n m) (v := .int n) hms y st J Q hf hmeth (by decide)
    (by cases c.mode <;> rfl) ?_ (downNext_eq n m) (by simpa using hfuel) hJ h0 hy
  intro y'
  rw [show (enumrKinds.map (enumrCallE true))[15]'_ = _ from enumrCallE_downto]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg, denoteArgs_nil,
    denoteArgs_cons, List.lookup]
  rfl

/-- `s.each_char` が渡す値の列（1文字の String）。 -/
def charVals (s : String) : List Value := (strChars s).map .str

@[simp] theorem charVals_length (s : String) : (charVals s).length = (strChars s).length := by simp [charVals]

theorem charNext_eq (s : String) (i : Nat) (st : St) : charNext s i st = (charVals s)[i]? := by
  simp [charNext, charVals]

/-- `s.each_char` の Enumerator の `%each_pack` は `s` の文字を順に渡す。 -/
theorem char_packSeq {ms : Methods} {a : Nat} {str : String} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .str str)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_char") (hfuel : (strChars str).length < c.fuel) :
    PackSeq ms c h a (charVals str) := by
  intro k y st J Q hh hJ h0 hy
  subst hh
  refine seq_enum_pack_stops (j := 16) (nxt := charNext str) (v := .str str) hms y st J Q hf hmeth (by decide)
    (by cases c.mode <;> rfl) ?_ (charNext_eq str) (by simpa using hfuel) hJ h0 hy
  intro y'
  rw [show (enumrKinds.map (enumrCallE true))[16]'_ = _ from enumrCallE_each_char]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, denoteArgs_nil,
    List.lookup]
  rfl

/-- レシーバが Enumerator・Hash・配列・StringIO でない Enumerator の `%next_ok` は nil を返し、状態を変えない（Range・Integer・String）。
StringIO の条件は docs/decisions/2026-12-21-stringio-unget-enumerator.md で、書き換えできる String（`.ref "String"`）でない条件 `i5` は
docs/decisions/2026-12-22-string-block-more.md で足した（書き換えのある String は、途中で書き換えたら意味論の対象外）。 -/
theorem plain_nextOkNil {ms : Methods} {a : Nat} {v : Value} {fs : List (String × Value)} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = v)
    (i1 : isAV v "Enumerator" = false) (i2 : isAV v "Hash" = false) (i3 : isAV v "Array" = false)
    (i4 : isAV v "StringIO" = false)
    (i5 : isAV v "String" = false ∨ ∃ s, v = .str s := by first | exact .inl rfl | exact .inr ⟨_, rfl⟩)
    (i6 : (∀ c b, v ≠ .ref c b) ∧ ∀ c gs, v ≠ .obj c gs := by exact ⟨by simp, by simp⟩) :
    NextOkNil ms h a := by
  refine ⟨PlainRoot.base hf hrecv i6.2 (fun c b hc => absurd hc (i6.1 c b)), ?_⟩
  intro k c st hh
  subst hh
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%next_ok" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_nextOk, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextOkE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [enumrNextOkE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, List.lookup, isAM, isAVH,
    caseM, caseO, caseSelect, denoteList]
  have r1 : ("Enumerator" ∈ reservedClassNames) = True := by simp; decide
  have r2 : ("Hash" ∈ reservedClassNames) = True := by simp; decide
  have r3 : ("Array" ∈ reservedClassNames) = True := by simp; decide
  have r4 : ("StringIO" ∈ reservedClassNames) = True := by simp; decide
  have r5 : ("String" ∈ reservedClassNames) = True := by simp; decide
  have ho := (PlainRoot.base hf hrecv i6.2 (fun c b hc => absurd hc (i6.1 c b))).ownRun
  rcases i5 with i5 | ⟨s, rfl⟩
  · simp [r1, r2, r3, r4, r5, i1, i2, i3, i4, i5, denoteArgs_cons, denoteArgs_nil, denote, dispatch_ownRun, selfVal, evalSelf,
      liftE, List.lookup, ho, Value.truthy, selfKey, rubym]
  · have i5 : isAV (.str s) "String" = true := by rfl
    have hmut : ∀ inv st1, primSendO c.mode inv (.str s) "%mut" [] st1 = (.ok (.bool false), st1) := by
      intro inv st1
      have hb : isBuiltinMethod "String" "%mut" = true := by decide
      simp [primSendO, runtimeName, Value.className, hb, evalSend, evalSendMore, strQueryNames, strMiscNames, strMiscSend, liftE]
    simp [r1, r2, r3, r4, r5, i1, i2, i3, i4, i5, enumrStrNextOkE, hmut, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf,
      hrecv, List.lookup, denoteArgs_nil, dispatch, dispatchO, strMiscSend]

theorem builtinEnumTarget_intTimes :
    builtinEnumTarget? "Integer#times" = some (enumrMakerM "Integer" ("times", "times", false), false) := by
  kernel_rfl

/-- `times_enumr` に、作った Enumerator には `to_enum` の大きさの印がないことを足した形。 -/
theorem times_enumr_sized {ms : Methods} {k : Nat} {n : Int} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Integer#times") :
    ∃ fs, dispatch (table ms (k + 2)) (.int n) "times" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      EnumSt (st.heap ++ [.fields fs]) st.heap.length (.int n) (.sym "times") .nil 0 none ∧
      Env.lookup fs enumrUnsized = .nil := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hb : isBuiltinMethod "Integer" "times" = false := by decide
  simp [dispatch, dispatchO, primSendO, runtimeName, Value.className, hb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_intTimes, invokeBuiltinO, invokeDefO, enumrMakerM,
    enumMethod, enumrNewE]
  simp [denote, rubym, selfVal, evalSelf, liftE, selfKey, denoteArgs_cons, denoteArgs_nil, newObj, ctorName,
    methodKey]
  have hpr : (Expr.new "Enumerator" [Expr.self, Expr.sym "times", Expr.nil]).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false, table_succ]
  simp [List.lookup, invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨⟨[("@%arg", Value.nil), ("@%meth", Value.sym "times"), ("@%recv", Value.int n)], by simp [fieldsGet],
    ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, enumrUnsized, Value.truthy]

/-- `n.times`（ブロックなし）は、ヒープの末尾に、`times` を覚えた Enumerator を作る（位置 0）。 -/
theorem times_enumr {ms : Methods} {k : Nat} {n : Int} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Integer#times") :
    ∃ fs, dispatch (table ms (k + 2)) (.int n) "times" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      EnumSt (st.heap ++ [.fields fs]) st.heap.length (.int n) (.sym "times") .nil 0 none := by
  obtain ⟨fs, h, hO, -⟩ := times_enumr_sized hms hr
  exact ⟨fs, h, hO⟩

theorem builtinEnumTarget_intUpto :
    builtinEnumTarget? "Integer#upto" = some (enumrMakerM "Integer" ("upto", "upto", true), false) := by
  kernel_rfl

/-- `n.upto(m)`（ブロックなし）は、ヒープの末尾に、`upto` と引数 `m` を覚えた Enumerator を作る（位置 0）。 -/
theorem upto_enumr {ms : Methods} {k : Nat} {n m : Int} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Integer#upto") :
    ∃ fs, dispatch (table ms (k + 2)) (.int n) "upto" [.int m] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      EnumSt (st.heap ++ [.fields fs]) st.heap.length (.int n) (.sym "upto") (.int m) 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hb : isBuiltinMethod "Integer" "upto" = false := by decide
  simp [dispatch, dispatchO, primSendO, runtimeName, Value.className, hb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_intUpto, invokeBuiltinO, invokeDefO, enumrMakerM,
    enumMethod, enumrNewE]
  have hpr : (Expr.new "Enumerator" [Expr.self, Expr.sym "upto", Expr.var cmpA]).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons, denoteArgs_nil, newObj, ctorName,
    methodKey, var, cmpA, table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨[("@%arg", Value.int m), ("@%meth", Value.sym "upto"), ("@%recv", Value.int n)], by simp [fieldsGet],
    ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, Value.truthy]

theorem builtinEnumTarget_intDownto :
    builtinEnumTarget? "Integer#downto" = some (enumrMakerM "Integer" ("downto", "downto", true), false) := by
  kernel_rfl

/-- `n.downto(m)`（ブロックなし）は、ヒープの末尾に、`downto` と引数 `m` を覚えた Enumerator を作る（位置 0）。 -/
theorem downto_enumr {ms : Methods} {k : Nat} {n m : Int} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Integer#downto") :
    ∃ fs, dispatch (table ms (k + 2)) (.int n) "downto" [.int m] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      EnumSt (st.heap ++ [.fields fs]) st.heap.length (.int n) (.sym "downto") (.int m) 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hb : isBuiltinMethod "Integer" "downto" = false := by decide
  simp [dispatch, dispatchO, primSendO, runtimeName, Value.className, hb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_intDownto, invokeBuiltinO, invokeDefO, enumrMakerM,
    enumMethod, enumrNewE]
  have hpr : (Expr.new "Enumerator" [Expr.self, Expr.sym "downto", Expr.var cmpA]).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons, denoteArgs_nil, newObj, ctorName,
    methodKey, var, cmpA, table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨[("@%arg", Value.int m), ("@%meth", Value.sym "downto"), ("@%recv", Value.int n)], by simp [fieldsGet],
    ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, Value.truthy]
theorem builtinEnumTarget_strEachChar :
    builtinEnumTarget? "String#each_char" = some (enumrMakerM "String" ("each_char", "each_char", false), false) := by
  kernel_rfl

/-- `s.each_char`（ブロックなし）は、ヒープの末尾に、`each_char` を覚えた Enumerator を作る（位置 0）。 -/
theorem each_char_enumr {ms : Methods} {k : Nat} {str : String} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "String#each_char") :
    ∃ fs, dispatch (table ms (k + 2)) (.str str) "each_char" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      EnumSt (st.heap ++ [.fields fs]) st.heap.length (.str str) (.sym "each_char") .nil 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hb : isBuiltinMethod "String" "each_char" = false := by decide
  simp [dispatch, dispatchO, primSendO, runtimeName, Value.className, hb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_strEachChar, invokeBuiltinO, invokeDefO, enumrMakerM,
    enumMethod, enumrNewE]
  simp [denote, rubym, selfVal, evalSelf, liftE, selfKey, denoteArgs_cons, denoteArgs_nil, newObj, ctorName,
    methodKey]
  have hpr : (Expr.new "Enumerator" [Expr.self, Expr.sym "each_char", Expr.nil]).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false, table_succ]
  simp [List.lookup, invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨[("@%arg", Value.nil), ("@%meth", Value.sym "each_char"), ("@%recv", Value.str str)], by simp [fieldsGet],
    ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, Value.truthy]


/-! ## 状態 `EnumObj` から一般の仕様の前提へ -/

theorem times_enum_src {ms : Methods} {a : Nat} {n : Int} {g : Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hO : EnumObj h a (.int n) (.sym "times") g) (hfuel : n.toNat < c.fuel) :
    PackSeq ms c h a (timesVals n) ∧ NextOkNil ms h a := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := hO
  exact ⟨times_packSeq hms hf hrecv hmeth (by simpa using hfuel), plain_nextOkNil hms hf hrecv rfl rfl rfl rfl⟩

theorem upto_enum_src {ms : Methods} {a : Nat} {n m : Int} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hO : EnumObj h a (.int n) (.sym "upto") (.int m)) (hfuel : rangeLen n m false < c.fuel) :
    PackSeq ms c h a (rangeVals n m false) ∧ NextOkNil ms h a := by
  obtain ⟨fs, hf, hrecv, hmeth, harg⟩ := hO
  exact ⟨upto_packSeq hms hf hrecv hmeth harg hfuel, plain_nextOkNil hms hf hrecv rfl rfl rfl rfl⟩

theorem downto_enum_src {ms : Methods} {a : Nat} {n m : Int} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hO : EnumObj h a (.int n) (.sym "downto") (.int m)) (hfuel : downLen n m < c.fuel) :
    PackSeq ms c h a (downVals n m) ∧ NextOkNil ms h a := by
  obtain ⟨fs, hf, hrecv, hmeth, harg⟩ := hO
  exact ⟨downto_packSeq hms hf hrecv hmeth harg hfuel, plain_nextOkNil hms hf hrecv rfl rfl rfl rfl⟩

theorem each_char_enum_src {ms : Methods} {a : Nat} {str : String} {g : Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hO : EnumObj h a (.str str) (.sym "each_char") g) (hfuel : (strChars str).length < c.fuel) :
    PackSeq ms c h a (charVals str) ∧ NextOkNil ms h a := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := hO
  exact ⟨char_packSeq hms hf hrecv hmeth hfuel, plain_nextOkNil hms hf hrecv rfl rfl rfl rfl⟩

end SpinelSem
