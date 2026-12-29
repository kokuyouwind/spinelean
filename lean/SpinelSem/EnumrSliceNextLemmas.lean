import SpinelSem.EnumrCallLemmas
import SpinelSem.AseqSelfLemmas

/-!
# Enumerator を受け手にした `each_slice` の Enumerator の `next`

docs/decisions/2026-12-07-enumerator-chain-next.md。

`n.times` などの Enumerator の `%each_pack` は、例外で抜けてよい形 `seq_enum_pack_E`・`times_chunkStopsE`
（docs/decisions/2026-12-07-times-stops.md）と、その系の `break` だけの形 `seq_enum_pack_W`・`times_packStopsW` をここに置く。
-/

namespace SpinelSem

/-! ## `times` などの Enumerator の `%each_pack`（ブロックが番地を書き換えてよい形） -/

/-- **`%each_pack` の一般の形（例外で抜けてよい形）**: 覚えたメソッド（`enumrKinds` の `j` 番目）の呼び出しが値の列 `ys` を順に渡す
組み込みの繰り返し（`blockLoop`）なら、`%each_pack` は `ys` を順にブロックに渡し、ブロックは成功して進むか、`break` か例外で
抜けてよい（`seq_enum_pack_W` の例外の場合を足した形）。 -/
theorem seq_enum_pack_E {W : Nat → Prop} {ms : Methods} {k a j : Nat} {f : String} {fs : List (String × Value)} {c : Ctx}
    {v : Value} {h : Heap} {nxt : Nat → St → Option Value} {ys : List Value}
    (hms : EnumrFree ms) (haW : ¬ W a) (hf : fieldsGet h a = some fs) (hmeth : Env.lookup fs enumrMeth = .sym f)
    (hj : j < (enumrKinds.map (enumrCallE true)).length)
    (hcs : caseSelect c.mode (Value.sym f) (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok j)
    (hrun : ∀ (y' : Blk) (s : St), fieldsGet s.heap a = some fs →
      denote (table ms (k + 1)) ((enumrKinds.map (enumrCallE true))[j]'hj) { mode := c.mode, fuel := c.fuel, blk := some y' }
        { env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)], out := s.out, heap := s.heap, frames := s.frames } =
      catchBrkO (blockLoop (packBlk ms k c y') nxt 0 c.fuel
        { env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)], out := s.out, heap := s.heap, frames := s.frames })
        (fun _ st' => (.ok v, st')))
    (hnx : ∀ i s, nxt i s = ys[i]?) (hfuel : ys.length < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun _ => True) h ys.length (seqR ys) := by
  intro y st J Q _ hst hJ hJh h0 hy
  have hf' : fieldsGet st.heap a = some fs := hst.fieldsGet haW hf
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%each_pack&" (by decide)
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
  simp only [hcs, caseO, pickM_denoteList_append _ _ _ j hj, hrun y st hf']
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let blk := packBlk ms k c y
  let I : Nat → St → Prop := fun i s => J i s ∧ HeapUpd W h s.heap ∧ s.env = P0
  let Q' : Error → St → Prop := fun e s => (∃ d w, e = .brkOut d w ∧ Q e s) ∨
    ∃ cl m rv, e = .exc cl m rv ∧ ∀ (E : Env), Q e { s with env := E }
  have hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', blk [ys[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [ys[i]] s = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨hJs, hhs, hes⟩
    have hJ1 := hJ i s (P0.set enumX ys[i]) hJs
    have hmk : List.lookup blockMarker (P0.set enumX ys[i]) = some (.bool true) := by
      simp [P0, Env.set, List.lookup, blockMarker, enumX]
    rcases hy i hi _ ys[i] hJ1 hhs ⟨hi, rfl⟩ with
      ⟨v, s', h1, he1, hh1, hJ2⟩ | ⟨d, w, s', h1, -, hQ⟩ | ⟨cl, m, rv, s', h1, hQ⟩
    · left
      refine ⟨v, { s' with env := P0 }, ?_, hJ _ _ _ hJ2, hhs.trans hh1, rfl⟩
      simp [blk, packBlk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, h1, Env.lookup_set_self]
      rw [he1]; simp [P0, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      refine ⟨_, { s' with env := restoreVars s.env [enumX, enumY] s'.env }, ?_, .inl ⟨d, w, rfl, hQ _⟩⟩
      simp [blk, packBlk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, h1, Env.lookup_set_self]
    · right
      refine ⟨.exc cl m rv, { s' with env := restoreVars P0 [enumX, enumY] s'.env }, ?_,
        .inr ⟨cl, m, rv, rfl, fun E => by simpa using hQ E⟩⟩
      simp [blk, packBlk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, h1, Env.lookup_set_self]
  rcases blockLoop_seq_stops hnx I Q' hstep c.fuel 0 { env := P0, out := st.out, heap := st.heap, frames := st.frames }
      (by omega) (by omega) (show I 0 _ from ⟨hJ 0 st P0 h0, hst, rfl⟩) with
    ⟨ws, s', hb, hJ', hh', -⟩ | ⟨e, s', hb, hk⟩
  · refine ⟨.ok v, { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hh', ?_⟩⟩
    · simp only [blk, P0] at hb; simp only [hb, catchBrkO]; rfl
    · simpa using hJ _ _ st.env hJ'
  · rcases hk with ⟨d, w, rfl, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
    · refine ⟨_, _, ?_, .inr ⟨_, rfl, hQ⟩⟩
      simp only [blk, P0] at hb; simp only [hb]; rfl
    · refine ⟨_, _, ?_, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩
      simp only [blk, P0] at hb; simp only [hb]; rfl

/-- **`n.times` の Enumerator の `%each_pack`（例外で抜けてよい形）**: `0, 1, …, n - 1` を順にブロックに渡し、ブロックは成功して
進むか、`break` か例外で抜けてよい（`times_packStopsW` の例外の場合を足した形）。 -/
theorem times_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a : Nat} {n : Int} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} (hms : EnumrFree ms) (haW : ¬ W a) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .int n)
    (hmeth : Env.lookup fs enumrMeth = .sym "times") (hfuel : (timesVals n).length < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun _ => True) h (timesVals n).length (seqR (timesVals n)) := by
  refine seq_enum_pack_E (j := 13) (nxt := timesNext n) (v := .int n) hms haW hf hmeth (by decide)
    (by cases c.mode <;> rfl) ?_ (timesNext_eq n) hfuel
  intro y' s hfs
  rw [show (enumrKinds.map (enumrCallE true))[13]'_ = _ from enumrCallE_times]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hfs, hrecv, denoteArgs_nil, List.lookup]
  rfl

/-- **`%each_pack` の一般の形（ブロックが番地 `W` を書き換えてよい形）**: `seq_enum_pack_r` の `PackStopsW` 版。覚えたメソッドの呼び出しが
値の列 `ys` を順に渡す組み込みの繰り返し（`blockLoop`）なら、`%each_pack` は `ys` を順にブロックに渡す（`seq_enum_pack_E` の系）。 -/
theorem seq_enum_pack_W {W : Nat → Prop} {ms : Methods} {k a j : Nat} {f : String} {fs : List (String × Value)} {c : Ctx}
    {v : Value} {h : Heap} {nxt : Nat → St → Option Value} {ys : List Value}
    (hms : EnumrFree ms) (haW : ¬ W a) (hf : fieldsGet h a = some fs) (hmeth : Env.lookup fs enumrMeth = .sym f)
    (hj : j < (enumrKinds.map (enumrCallE true)).length)
    (hcs : caseSelect c.mode (Value.sym f) (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok j)
    (hrun : ∀ (y' : Blk) (s : St), fieldsGet s.heap a = some fs →
      denote (table ms (k + 1)) ((enumrKinds.map (enumrCallE true))[j]'hj) { mode := c.mode, fuel := c.fuel, blk := some y' }
        { env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)], out := s.out, heap := s.heap, frames := s.frames } =
      catchBrkO (blockLoop (packBlk ms k c y') nxt 0 c.fuel
        { env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)], out := s.out, heap := s.heap, frames := s.frames })
        (fun _ st' => (.ok v, st')))
    (hnx : ∀ i s, nxt i s = ys[i]?) (hfuel : ys.length < c.fuel) :
    PackStopsW W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      h ys.length (seqR ys) :=
  packStopsW_of_chunkStopsE (seq_enum_pack_E hms haW hf hmeth hj hcs hrun hnx hfuel)

/-- **`n.times` の Enumerator の `%each_pack`（ブロックが番地 `W` を書き換えてよい形）**: `0, 1, …, n - 1` を順にブロックに渡す（`times_chunkStopsE` の系）。 -/
theorem times_packStopsW {W : Nat → Prop} {ms : Methods} {k a : Nat} {n : Int} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (haW : ¬ W a) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .int n)
    (hmeth : Env.lookup fs enumrMeth = .sym "times") (hfuel : (timesVals n).length < c.fuel) :
    PackStopsW W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      h (timesVals n).length (seqR (timesVals n)) :=
  packStopsW_of_chunkStopsE (times_chunkStopsE hms haW hf hrecv hmeth hfuel)

/-! ## 区切りの途中（`each_slice` の本体が組み立てかけの配列） -/

theorem div_succ_lt {n i : Nat} (h : i % n + 1 < n) : (i + 1) / n = i / n := by
  have h1 := Nat.mod_add_div i n
  exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.succ_mul, Nat.mul_comm]; omega)

theorem div_succ_eq {n i : Nat} (h : i % n + 1 = n) : (i + 1) / n = i / n + 1 := by
  have h1 := Nat.mod_add_div i n
  exact Nat.div_eq_of_lt_le (by rw [Nat.succ_mul, Nat.mul_comm]; omega) (by rw [Nat.succ_mul, Nat.succ_mul, Nat.mul_comm]; omega)

/-- `ys` の先頭 `i` 個を `n` 個ずつに分けたときの、最後の組み立てかけの区切り（`i` が `n` の倍数なら空）。 -/
def slicePart (ys : List Value) (n i : Nat) : List Value := (ys.take i).drop (i / n * n)

theorem slicePart_length {ys : List Value} {n i : Nat} (hi : i ≤ ys.length) : (slicePart ys n i).length = i % n := by
  have h1 : i / n * n ≤ i := Nat.div_mul_le_self i n
  have h2 := Nat.mod_add_div i n
  simp [slicePart, Nat.min_eq_left hi]
  rw [Nat.mul_comm] at h2
  omega

theorem slicePart_succ {ys : List Value} {n i : Nat} (hi : i < ys.length) (hm : i % n + 1 < n) :
    slicePart ys n (i + 1) = slicePart ys n i ++ [ys[i]] := by
  have h1 : i / n * n ≤ i := Nat.div_mul_le_self i n
  simp only [slicePart, div_succ_lt hm, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  rw [List.drop_append_of_le_length (by simp; omega)]

theorem slicePart_full {ys : List Value} {n i : Nat} (hi : i < ys.length) (hm : i % n + 1 = n) :
    slicePart ys n i ++ [ys[i]] = sliceAt ys n (i / n) ∧ slicePart ys n (i + 1) = [] := by
  have h1 : i / n * n ≤ i := Nat.div_mul_le_self i n
  have h2 := Nat.mod_add_div i n
  rw [Nat.mul_comm] at h2
  constructor
  · have : slicePart ys n i ++ [ys[i]] = (ys.take (i + 1)).drop (i / n * n) := by
      simp only [slicePart, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
      rw [List.drop_append_of_le_length (by simp; omega)]
    rw [this, List.drop_take, sliceAt]
    congr 1; omega
  · simp only [slicePart, div_succ_eq hm]
    apply List.drop_of_length_le
    simp; rw [Nat.succ_mul]; omega

theorem slicePart_zero {ys : List Value} {n : Nat} : slicePart ys n 0 = [] := by
  simp [slicePart]

theorem slicePart_end {ys : List Value} {n : Nat} (hn : 0 < n) :
    slicePart ys n ys.length = sliceAt ys n (ys.length / n) := by
  have h2 := Nat.mod_add_div ys.length n
  have h3 := Nat.mod_lt ys.length hn
  rw [Nat.mul_comm] at h2
  simp only [slicePart, sliceAt, List.take_length]
  rw [List.take_of_length_le (by simp; omega)]

/-! ## Enumerator の `each_slice(n) { ... }`（Enumerable の本体） -/

/-- Enumerator の `each_slice` の本体（Enumerable の `each_slice` の `each` を `%each_pack` にし、ブロックなしなら Enumerator を作る形）。 -/
def enumrEachSliceBody : Expr :=
  .seq (.assign "%mixed" .nil) <| enumSizeArgE "each_slice" "invalid slice size" (.ite .blockGiven
    (.seq (.assign enumR (.arr []))
      (.seq (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar] (.seq (enumPushE enumR (.var enumX))
           (.ite (.binop .eq (.send (.var enumR) "length" []) (.var cmpA))
             (.seq (.yield [.var enumR]) (.assign enumR (.arr []))) .nil)))
         (.seq (.ite (.binop .gt (.send (.var enumR) "length" []) (.int 0)) (.yield [.var enumR]) .nil) .self)))
    (enumrNewE "each_slice" (.var cmpA)))

theorem builtinEnumTarget_enumrEachSlice :
    builtinEnumTarget? "Enumerator#each_slice&" =
      some (enumMethod "Enumerator" "each_slice" [cmpA] [] enumrEachSliceBody, true) := by
  kernel_rfl

/-- `each_slice(n)` の `i` 番目の区切り: ヒープの配列で、中身は `sliceAt ys n i`。 -/
def eachSliceR (ys : List Value) (n : Nat) : Nat → Heap → Value → Prop :=
  fun i H v => ∃ q, v = .ref "Array" q ∧ arrGet H q = some (sliceAt ys n i)

/-- 呼び出しの前のヒープ `h` より後ろの番地は書き換えてよいことにしても、`HeapUpd` は変わらない。 -/
theorem heapUpd_tail_iff {W : Nat → Prop} {h H : Heap} : HeapUpd (fun j => W j ∨ h.length ≤ j) h H ↔ HeapUpd W h H :=
  ⟨fun hu => ⟨hu.1, fun i hi hw => hu.2 i hi (fun h' => h'.elim hw (by omega))⟩, HeapUpd.mono (fun _ h => .inl h)⟩

/-- Enumerator の `each_slice` の本体で `%each_pack` に渡すブロックの本体（`%r << %x` のあと、`n` 個たまったら `yield` して新しい配列にする）。 -/
abbrev sliceBlkM (call : Callee) : RubyM Value := do
  let x ← var "%r"
  let x_1 ← denoteArgs call [Expr.var enumX]
  let _ ← dispatch call x "<<" x_1
  let x ← var "%r"
  let x_2 ← denoteArgs call []
  let x ← dispatch call x "length" x_2
  let x_3 ← var "%a"
  let __do_lift ← binop BinOp.eq x x_3
  if __do_lift.truthy = true then do
      let x ← denoteArgs call [Expr.var "%r"]
      let _ ← yieldM x
      let x ← denoteArgs call []
      let __do_lift ← arrLit x
      assign "%r" __do_lift
    else pure Value.nil

/-- `each_slice` の `%each_pack` に渡すブロックの不変条件: `i` 個を受け取ったあと。メソッドのローカル変数 `E`（`frames` の先頭）の
`%r` は組み立てかけの区切り `slicePart ys n i` の配列（番地 `q`）。利用者のブロックの不変条件 `J` は、それまでに渡した区切りの数
`i / n` について、区切りの配列を作る前のヒープ `H1` で成り立つ。組み立てかけの配列の番地 `q` は、中の `%each_pack` に
渡すブロックが書き換えてよい番地 `Wq` に入る（以前は `Wq q` が `h.length ≤ q`）。 -/
def SliceInv (J : Nat → St → Prop) (ys : List Value) (n a : Nat) (Wq : Nat → Prop) (i : Nat) (s : St) : Prop :=
  ∃ E F E2 H1 t q, s.frames = E :: F ∧ List.lookup "%r" E = some (.ref "Array" q) ∧
    List.lookup blockMarker E = some (.bool true) ∧ List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧
    List.lookup "%c" E = none ∧ List.lookup "%a" E = some (.int n) ∧ List.lookup "self" E = some (.ref "Enumerator" a) ∧
    s.heap = H1 ++ t ∧ H1.length ≤ q ∧ Wq q ∧ arrGet s.heap q = some (slicePart ys n i) ∧ i ≤ ys.length ∧
    J (i / n) { env := E2, out := s.out, heap := H1, frames := F }

theorem SliceInv.env {J : Nat → St → Prop} {ys : List Value} {n a : Nat} {Wq : Nat → Prop} {i : Nat} {s : St}
    (hs : SliceInv J ys n a Wq i s) (e : Env) : SliceInv J ys n a Wq i { s with env := e } := by
  obtain ⟨E, F, E2, H1, t, q, hF, rest⟩ := hs
  exact ⟨E, F, E2, H1, t, q, hF, rest⟩

theorem SliceInv.append {J : Nat → St → Prop} {ys : List Value} {n a : Nat} {Wq : Nat → Prop} {i : Nat} {s : St}
    (hs : SliceInv J ys n a Wq i s) (t2 : Heap) : SliceInv J ys n a Wq i { s with heap := s.heap ++ t2 } := by
  obtain ⟨E, F, E2, H1, t, q, hF, h1, h2, h3, h4, h5, h6, h7, hH, hq1, hq2, hg, hi, hJ⟩ := hs
  exact ⟨E, F, E2, H1, t ++ t2, q, hF, h1, h2, h3, h4, h5, h6, h7, by simp [hH], hq1, hq2, arrGet_append_list hg t2, hi, hJ⟩

/-- `SliceInv` の、本体の `self` を任意の値 `sv` にした形（Range の `each_slice` では `self` が Range）。
`SliceInv J ys n a` は `SliceInvV J ys n (.ref "Enumerator" a)` と定義の上で同じ。 -/
def SliceInvV (J : Nat → St → Prop) (ys : List Value) (n : Nat) (sv : Value) (Wq : Nat → Prop) (i : Nat) (s : St) : Prop :=
  ∃ E F E2 H1 t q, s.frames = E :: F ∧ List.lookup "%r" E = some (.ref "Array" q) ∧
    List.lookup blockMarker E = some (.bool true) ∧ List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧
    List.lookup "%c" E = none ∧ List.lookup "%a" E = some (.int n) ∧ List.lookup "self" E = some sv ∧
    s.heap = H1 ++ t ∧ H1.length ≤ q ∧ Wq q ∧ arrGet s.heap q = some (slicePart ys n i) ∧ i ≤ ys.length ∧
    J (i / n) { env := E2, out := s.out, heap := H1, frames := F }

/-- **区切りを組み立てるブロックの本体の1回ぶん**: `slice_blk_stepEQ` の中身を、ブロックの本体 `sliceBlkM` を走らせた結果について
言う形（本体の `self` は任意の値 `sv`）。`frames` の先頭 `E` が `each_slice` の本体のローカル変数で、本体は `E` に `%x` を束縛した
ローカル変数と残りの `frames` `F` で走る。利用者のブロックに区切りを渡すときのヒープは、受けたときのヒープ `s.heap` から、組み立てかけの
区切りの配列（`E` の `%r`）とヒープの末尾だけを書き換えたもの（`hY` の前提）。渡す区切りは `i / n` 番目（`hY` の最後の前提）。渡す値をヒープの関係で追う呼び出し側（Hash の
`each_slice`）は、この前提で、前に受けた値の配列が区切りを渡すときにも変わっていないことを言う。区切りが満ちなかった回
（`i % n + 1 < n`）は利用者のブロックを呼ばないので、書き換えるのは組み立てかけの区切りの配列だけ（結論の最後）。 -/
theorem slice_blk_runEQH {W Wu Wi Wq : Nat → Prop} {ms : Methods} {k n : Nat} {sv : Value} {c : Ctx} {Y : Blk} {h : Heap}
    {ys : List Value} {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n)
    (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWq : ∀ j, Wq j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (i : Nat) (hi : i < ys.length) (s : St) (hs : SliceInvV J ys n sv Wq i s)
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wq j) (E : Env) (F : List Env) (hF : s.frames = E :: F)
    (hY : ∀ j, j < sliceLen ys.length n → ∀ s1 v, J j s1 → HeapUpd W h s1.heap →
      eachSliceR ys n j s1.heap v → (∃ q, v = .ref "Array" q ∧ Wq q) →
      HeapUpd (fun j => List.lookup "%r" E = some (.ref "Array" j) ∨ s.heap.length ≤ j) s.heap s1.heap → j * n + n ≤ i + 1 →
      j = i / n →
      (∃ v' s', Y [v] s1 = (.ok v', s') ∧ s'.env = s1.env ∧ HeapUpd Wu s1.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s1 = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s1 = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    (∃ v' s', sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.ok v', s') ∧
        HeapUpd (fun j => Wu j ∨ List.lookup "%r" E = some (.ref "Array" j) ∨ s.heap.length ≤ j) s.heap s'.heap ∧
        SliceInvV J ys n sv Wq (i + 1) { s' with frames := restoreVars E [enumX, enumY, cmpVar] s'.env :: s'.frames } ∧
        (i % n + 1 < n → List.lookup "%r" (restoreVars E [enumX, enumY, cmpVar] s'.env) = List.lookup "%r" E ∧
          HeapUpd (fun j => List.lookup "%r" E = some (.ref "Array" j)) s.heap s'.heap)) ∨
    (∃ d w s', sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
    (∃ cl m rv s', sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E }) := by
  obtain ⟨E', F', E2, H1, t, q, hF', hr, hm, hx, hy, hc, ha, hself, hH, hq1, hq2, hg, hil, hJ⟩ := hs
  rw [hF, List.cons.injEq] at hF'
  obtain ⟨rfl, rfl⟩ := hF'
  have hql : q < s.heap.length := arrGet_lt hg
  have hplen : (slicePart ys n i).length = i % n := slicePart_length (by omega)
  let H2 := s.heap.set q (.arr (slicePart ys n i ++ [ys[i]]))
  have hg2 : arrGet H2 q = some (slicePart ys n i ++ [ys[i]]) := arrGet_set_self hql _
  have hu2 : HeapUpd Wi s.heap H2 := HeapUpd.set (hWq _ hq2) _
  obtain ⟨t2, ht2⟩ := set_append_ext (t := t) hq1 (.arr (slicePart ys n i ++ [ys[i]]))
  have hH2 : H2 = H1 ++ t2 := by simp only [H2, hH]; exact ht2
  have hm1 : List.lookup blockMarker (E.set "%x" ys[i]) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide)]; exact hm
  have hr1 : (E.set "%x" ys[i]).lookup "%r" = .ref "Array" q :=
    Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)
  have ha1 : (E.set "%x" ys[i]).lookup "%a" = .int n :=
    Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact ha)
  have hpush : arraySendO c.mode q "<<" [ys[i]] { env := E.set "%x" ys[i], out := s.out, heap := s.heap, frames := F } =
      (.ok (.ref "Array" q), { env := E.set "%x" ys[i], out := s.out, heap := H2, frames := F }) := by
    simp [arraySendO, hg, St.setHeap, H2]
  have hlen : arraySendO c.mode q "length" [] { env := E.set "%x" ys[i], out := s.out, heap := H2, frames := F } =
      (.ok (.int ((i % n + 1 : Nat) : Int)), { env := E.set "%x" ys[i], out := s.out, heap := H2, frames := F }) := by
    simp [arraySendO, hg2, hplen]
  by_cases hfull : i % n + 1 = n
  · have hlt : i / n < sliceLen ys.length n :=
      (lt_sliceLen_iff hn).2 (Nat.lt_of_le_of_lt (Nat.div_mul_le_self i n) hi)
    obtain ⟨hfa, hfb⟩ := slicePart_full hi hfull
    have hJ2 : J (i / n) { env := E.set "%x" ys[i], out := s.out, heap := H2, frames := F } := by
      have := hJe _ _ (E.set "%x" ys[i]) (hJh _ _ t2 hJ)
      rw [hH2]; simpa using this
    have hU2 : HeapUpd W h H2 := heapUpd_tail_iff.1 ((hu.trans hu2).mono hWin)
    have hR : eachSliceR ys n (i / n) H2 (.ref "Array" q) := ⟨q, rfl, by rw [hg2, hfa]⟩
    have hyl : yieldM [Value.ref "Array" q] { mode := c.mode, fuel := c.fuel, blk := some Y }
        { env := E.set "%x" ys[i], out := s.out, heap := H2, frames := F } =
        Y [Value.ref "Array" q] { env := E.set "%x" ys[i], out := s.out, heap := H2, frames := F } :=
      yieldM_run rfl hm1 _
    rcases hY (i / n) hlt _ _ hJ2 hU2 hR ⟨q, rfl, hq2⟩
        (HeapUpd.set (W := fun j => List.lookup "%r" E = some (.ref "Array" j) ∨ s.heap.length ≤ j) (.inl hr) _)
        (by have := Nat.div_add_mod i n; rw [Nat.mul_comm] at this; omega) rfl with ⟨v', s3, hY2, he3, hu3, hJ3⟩ | ⟨d, w, s3, hY2, hd, hQ⟩ | ⟨cl, m, rv, s3, hY2, hQ⟩
    · have hrun : sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y }
          { s with env := E.set "%x" ys[i], frames := F } =
          (.ok (.ref "Array" s3.heap.length), St.mk ((E.set "%x" ys[i]).set "%r" (.ref "Array" s3.heap.length)) s3.out
            (s3.heap ++ [.arr []]) s3.frames) := by
        simp at he3
        simp [var, denoteArgs_cons, denoteArgs_nil, denote, rubym, hr1, ha1, dispatch_array, hpush, hlen, evalBinOp,
          Env.lookup_set_self, hfull, enumX, liftE, intBinOp, hyl, hY2, he3, arrLit, allocO]
      left
      refine ⟨_, _, hrun, (HeapUpd.set (W := (fun j => Wu j ∨ List.lookup "%r" E = some (.ref "Array" j) ∨ s.heap.length ≤ j)) (.inr (.inl hr)) _).trans
        ((hu3.mono fun _ h => .inl h).trans (HeapUpd.append _ _ _)), ?_, fun h => absurd hfull (by omega)⟩
      refine ⟨restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" ys[i]).set "%r" (.ref "Array" s3.heap.length)), s3.frames, s3.env,
        s3.heap, [.arr []], s3.heap.length, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, Nat.le_refl _, ?_, ?_, by omega, ?_⟩
      all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
      · simp [lookup_set_self]
      · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
      · simp
      · simp
      · simp
      · simp [lookup_set_ne, ha]
      · simp [lookup_set_ne, hself]
      · exact hfresh _ (by have h3 := hu3.1; simp only [H2, List.length_set] at h3; exact h3)
      · rw [hfb]; simp [arrGet]
      · rw [div_succ_eq hfull]; exact hJ3
    · have hrun : sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y }
          { s with env := E.set "%x" ys[i], frames := F } = (.error (.brkOut d w), s3) := by
        simp [var, denoteArgs_cons, denoteArgs_nil, denote, rubym, hr1, ha1, dispatch_array, hpush, hlen, evalBinOp,
          Env.lookup_set_self, hfull, enumX, liftE, intBinOp, hyl, hY2]
      right; left
      exact ⟨d, w, _, hrun, hd, hQ⟩
    · have hrun : sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y }
          { s with env := E.set "%x" ys[i], frames := F } = (.error (.exc cl m rv), s3) := by
        simp [var, denoteArgs_cons, denoteArgs_nil, denote, rubym, hr1, ha1, dispatch_array, hpush, hlen, evalBinOp,
          Env.lookup_set_self, hfull, enumX, liftE, intBinOp, hyl, hY2]
      right; right
      exact ⟨cl, m, rv, _, hrun, hQ⟩
  · have hlt' : i % n + 1 < n := by have := Nat.mod_lt i hn; omega
    have hrun : sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } =
        (.ok .nil, { env := E.set "%x" ys[i], out := s.out, heap := H2, frames := F }) := by
      simp [var, denoteArgs_cons, denoteArgs_nil, denote, rubym, hr1, ha1, dispatch_array, hpush, hlen, evalBinOp,
        Env.lookup_set_self, enumX, liftE, intBinOp]
      omega
    left
    refine ⟨.nil, _, hrun, HeapUpd.set (W := (fun j => Wu j ∨ List.lookup "%r" E = some (.ref "Array" j) ∨ s.heap.length ≤ j)) (.inr (.inl hr)) _, ?_,
      fun _ => ⟨by simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]; simp [lookup_set_ne],
        HeapUpd.set (W := fun j => List.lookup "%r" E = some (.ref "Array" j)) hr _⟩⟩
    refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" ys[i]), F, E2, H1, t2, q, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hH2, hq1, hq2, ?_, by omega, ?_⟩
    all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
    · simp [lookup_set_ne, hr]
    · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
    · simp
    · simp
    · simp
    · simp [lookup_set_ne, ha]
    · simp [lookup_set_ne, hself]
    · rw [slicePart_succ hi hlt']; exact hg2
    · rw [div_succ_lt hlt']; exact hJ

/-- **区切りを組み立てるブロックの本体の1回ぶん**: `slice_blk_runEQH` の、利用者のブロックに渡すときのヒープと受けたときのヒープの関係を
使わない形（主張は変えていない）。 -/
theorem slice_blk_runEQ {W Wi Wq : Nat → Prop} {ms : Methods} {k n : Nat} {sv : Value} {c : Ctx} {Y : Blk} {h : Heap}
    {ys : List Value} {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n)
    (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Wi j) (hWq : ∀ j, Wq j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hY : ∀ j, j < sliceLen ys.length n → ∀ s v, J j s → HeapUpd W h s.heap →
      eachSliceR ys n j s.heap v → (∃ q, v = .ref "Array" q ∧ Wq q) →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E }))
    (i : Nat) (hi : i < ys.length) (s : St) (hs : SliceInvV J ys n sv Wq i s)
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wq j) (E : Env) (F : List Env) (hF : s.frames = E :: F) :
    (∃ v' s', sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.ok v', s') ∧ HeapUpd Wi s.heap s'.heap ∧
        SliceInvV J ys n sv Wq (i + 1) { s' with frames := restoreVars E [enumX, enumY, cmpVar] s'.env :: s'.frames }) ∨
    (∃ d w s', sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
    (∃ cl m rv s', sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E }) := by
  have hrq : ∀ j, List.lookup "%r" E = some (.ref "Array" j) → Wq j := by
    obtain ⟨E', F', _, _, _, q, hF', hr, -, -, -, -, -, -, -, -, hq2, -⟩ := hs
    rw [hF, List.cons.injEq] at hF'
    obtain ⟨rfl, rfl⟩ := hF'
    intro j hj; rw [hr] at hj; cases hj; exact hq2
  rcases slice_blk_runEQH hn hWin hWq hJe hJh i hi s hs hu hfresh E F hF
      (fun j hj s1 v hJ hu hR hq _ _ _ => hY j hj s1 v hJ hu hR hq) with ⟨v', s', h1, h2, h3, -⟩ | h | h
  · exact .inl ⟨v', s', h1, h2.mono fun j hj => hj.elim (hWW j) (fun hj => hj.elim (fun hr => hWq j (hrq j hr))
      (fun hf => hWq j (hfresh j hf))), h3⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **`each_slice` の `%each_pack` に渡すブロックの1回ぶん（区切りの配列の番地の条件 `Wq` つき）**: `slice_blk_stepE` の、
組み立てかけの区切りの配列の番地が満たす条件 `Wq`（`Wi` に含まれる）を不変条件に持ち、利用者のブロックに渡す区切りの配列の番地が
`Wq` を満たすことも渡す形。`Wq` に「呼び出しより後ろ」を入れると、区切りの配列がもとからある番地でないことが言える。
`slice_blk_runEQ` から出す（主張は変えていない）。 -/
theorem slice_blk_stepEQ {W Wi Wq : Nat → Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {Y : Blk} {h : Heap} {ys : List Value}
    {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n)
    (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Wi j) (hWq : ∀ j, Wq j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hY : ∀ j, j < sliceLen ys.length n → ∀ s v, J j s → HeapUpd W h s.heap →
      eachSliceR ys n j s.heap v → (∃ q, v = .ref "Array" q ∧ Wq q) →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E }))
    (i : Nat) (hi : i < ys.length) (s : St) (hs : SliceInv J ys n a Wq i s)
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wq j) :
    (∃ v' s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y })
        [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd Wi s.heap s'.heap ∧
        SliceInv J ys n a Wq (i + 1) s') ∨
    (∃ d w s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y })
        [ys[i]] s = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E, frames := s'.frames.tail }) ∨
    (∃ cl m rv s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2))
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E, frames := s'.frames.tail }) := by
  obtain ⟨E, F, _, _, _, _, hF, -⟩ := id hs
  rw [yieldBlkO_cons hF, show bindParams E [enumX] (yieldArgs [enumX] [ys[i]] s.heap) = E.set "%x" ys[i] by
    simp [bindParams, yieldArgs_one, enumX]]
  rcases slice_blk_runEQ (sv := .ref "Enumerator" a) (ms := ms) (k := k) (c := c) (Q := Q) (Fl := Fl) hn hWin hWW hWq hJe hJh
      hY i hi s hs hu hfresh E F hF with ⟨v', s', h1, h2, h3⟩ | ⟨d, w, s', h1, h2, h3⟩ | ⟨cl, m, rv, s', h1, h2⟩
  · left
    exact ⟨v', { s' with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s'.env :: s'.frames },
      by rw [h1]; rfl, rfl, h2, h3⟩
  · right; left
    exact ⟨d, w, { s' with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s'.env :: s'.frames },
      by rw [h1]; rfl, h2, fun E' => h3 E'⟩
  · right; right
    exact ⟨cl, m, rv, { s' with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s'.env :: s'.frames },
      by rw [h1]; rfl, fun E' => h2 E'⟩

/-- **`each_slice` の `%each_pack` に渡すブロックの1回ぶん**: `i` 番目の値を組み立てかけの区切りに足し、`n` 個たまったら利用者の
ブロックに渡して新しい配列にする。利用者のブロックが `break` か例外で抜けたら、そのまま抜ける（例外のときは積んだ変数を戻す）。
`slice_blk_stepEQ` の `Wq` を `Wi` にした系。 -/
theorem slice_blk_stepE {W Wi : Nat → Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {Y : Blk} {h : Heap} {ys : List Value}
    {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n)
    (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hY : ∀ j, j < sliceLen ys.length n → ∀ s v, J j s → HeapUpd W h s.heap → eachSliceR ys n j s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E }))
    (i : Nat) (hi : i < ys.length) (s : St) (hs : SliceInv J ys n a Wi i s)
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wi j) :
    (∃ v' s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y })
        [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd Wi s.heap s'.heap ∧
        SliceInv J ys n a Wi (i + 1) s') ∨
    (∃ d w s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y })
        [ys[i]] s = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E, frames := s'.frames.tail }) ∨
    (∃ cl m rv s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2))
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E, frames := s'.frames.tail }) :=
  slice_blk_stepEQ hn hWin hWW (fun _ h => h) hJe hJh (fun j hj s v hJ hu hR _ => hY j hj s v hJ hu hR) i hi s hs hu hfresh

/-- **`each_slice` の `%each_pack` に渡すブロックの1回ぶん（`break` だけで抜ける形）**: `slice_blk_stepE` の系。 -/
theorem slice_blk_step {W Wi : Nat → Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {Y : Blk} {h : Heap} {ys : List Value}
    {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n)
    (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hY : ∀ j, j < sliceLen ys.length n → ∀ s v, J j s → HeapUpd W h s.heap → eachSliceR ys n j s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }))
    (i : Nat) (hi : i < ys.length) (s : St) (hs : SliceInv J ys n a Wi i s)
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wi j) :
    (∃ v' s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y })
        [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd Wi s.heap s'.heap ∧
        SliceInv J ys n a Wi (i + 1) s') ∨
    (∃ d w s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y })
        [ys[i]] s = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E, frames := s'.frames.tail }) := by
  rcases slice_blk_stepE (Q := fun e s => Q e s ∧ ∃ d w, e = .brkOut d w) (ms := ms) (k := k) (c := c) hn hWin hWW hJe hJh
      (fun j hj s v hJ hu hR => (hY j hj s v hJ hu hR).imp id
        (fun ⟨d, w, s', h1, h2, h3⟩ => .inl ⟨d, w, s', h1, h2, fun E => ⟨h3 E, d, w, rfl⟩⟩)) i hi s hs hu hfresh with
    h | ⟨d, w, s', h1, h2, h3⟩ | ⟨cl, m, rv, s', -, hQ⟩
  · exact .inl h
  · exact .inr ⟨d, w, s', h1, h2, fun E => (h3 E).1⟩
  · obtain ⟨-, d, w, he⟩ := hQ []
    cases he

theorem sliceLen_of_dvd {L n : Nat} (hn : 0 < n) (h : L % n = 0) : sliceLen L n = L / n := by
  have h1 := Nat.mod_add_div L n
  unfold sliceLen
  exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.succ_mul, Nat.mul_comm]; omega)
theorem sliceLen_of_ndvd {L n : Nat} (hn : 0 < n) (h : L % n ≠ 0) : sliceLen L n = L / n + 1 := by
  have h1 := Nat.mod_add_div L n
  have h2 : L % n < n := Nat.mod_lt L hn
  unfold sliceLen
  exact Nat.div_eq_of_lt_le (by rw [Nat.succ_mul, Nat.mul_comm]; omega) (by rw [Nat.succ_mul, Nat.succ_mul, Nat.mul_comm]; omega)

/-- **Enumerator の `each_slice(n) { ... }` の一般形**: 中の `%each_pack` の約束を、呼び出す時点のヒープの長さ `L` ごとに
受け取る形。`each_slice` は組み立てかけの配列を呼び出しの時点のヒープの末尾（番地 `L - 1`）に作ってから中の `%each_pack` を
（ヒープの長さ `L` で）呼ぶ。中のブロックが書き換えてよい番地 `Win L` は、利用者のブロックの `W` と、組み立てかけの配列（最初の配列
`L - 1` と、中のブロックを呼んだ時点より後ろに作る配列 `hfresh`）を含む。値の関係 `Rin L` は `seqR ys` より強くてよい。 -/
theorem enumr_each_slice_stopsG {W : Nat → Prop} {Win : Nat → Nat → Prop} {Rin : Nat → Nat → Heap → Value → Prop}
    {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#each_slice&") (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hWin : ∀ L j, Win L j → W j ∨ h.length ≤ j) (hWW : ∀ L j, W j → Win L j)
    (hfirst : ∀ q, h.length ≤ q → Win (q + 1) q)
    (hfresh : ∀ L i H v j, h.length ≤ H.length → Rin L i H v → H.length ≤ j → Win L j)
    (hRin : ∀ L i H v, Rin L i H v → seqR ys i H v)
    (hin : ∀ L, ChunkStopsW (Win L)
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L) h ys.length (Rin L)) :
    PackStopsW W (fun y s => table ms (k + 3) (blockName "Enumerator#each_slice") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) h (sliceLen ys.length n) (eachSliceR ys n) := by
  intro Y st J Q hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrEachSliceBody.hasProcRet = false := by decide
  have hlt : ¬ ((4611686018427387904 : Int) ≤ (n : Int)) := by omega
  have hn0 : n ≠ 0 := by omega
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEachSlice]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [enumrEachSliceBody, enumSizeArgE, numNotIntE, argErrE, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    enumPushE, Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, cmpA, isAVH, isAV, Value.className, classAncestors, objectTail,
    reservedClassNames, evalBinOp_le, evalBinOp_ge, hlt, hn0,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  let q0 := st.heap.length
  let E1 : Env := [("%r", .ref "Array" q0), ("%mixed", .nil), ("%block", .bool true), ("self", .ref "Enumerator" a), ("%a", .int n)]
  let B := yieldBlkO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y })
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧
    ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }
  let L := q0 + 1
  have hJ'0 : SliceInv J ys n a (Win L) 0 (St.mk E1 st.out (st.heap ++ [.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, st.env, st.heap, [.arr []], q0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
      hfirst _ hst.1, ?_, Nat.zero_le _, by simpa using hJ0⟩
    rw [slicePart_zero]; simp [arrGet, q0]
  obtain ⟨r, s', hrun, hcase⟩ := hin L B (St.mk E1 st.out (st.heap ++ [.arr []]) (E1 :: st.frames)) (SliceInv J ys n a (Win L)) Q'
    (by simp [L, q0]) ((hst.mono (hWW L)).trans (HeapUpd.append _ _ _)) (fun _ _ e hs => hs.env e) (fun _ _ t hs => hs.append t)
    hJ'0
    (fun i hi s v hs hu hR => by
      have hfr : ∀ j, s.heap.length ≤ j → Win L j := fun j hj => hfresh L i s.heap v j hu.1 hR hj
      obtain ⟨_, hv⟩ := hRin L i s.heap v hR
      subst hv
      exact (slice_blk_step hn (hWin L) (hWW L) hJe hJh hY i hi s hs hu hfr).imp id
        (fun ⟨d, w, s', h1, hd, hQ⟩ => ⟨d, w, s', h1, by simp; omega, fun _ => ⟨d, w, rfl, hd, hQ⟩⟩))
  dsimp only at hrun
  rcases hcase with ⟨x, rfl, he', hu', hJL⟩ | ⟨e, rfl, d, w, rfl, hd, hQ⟩
  · obtain ⟨E, F, E2, H1, t, q, hF, hr, hm, hx, hy, hc, ha, hself, hH, hq1, hq2, hg, hil, hJ⟩ := hJL
    have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) hrun hF
    erw [hcb]
    have hlen : (slicePart ys n ys.length).length = ys.length % n := slicePart_length (Nat.le_refl _)
    have hr0 : List.lookup "%r" E = some (.ref "Array" q) := hr
    have hJs : J (ys.length / n) { env := E, out := s'.out, heap := s'.heap, frames := F } := by
      have := hJe _ _ E (hJh _ _ t hJ); rw [hH]; simpa using this
    have hUs : HeapUpd W h s'.heap := heapUpd_tail_iff.1 (hu'.mono (hWin L))
    simp [hr0, dispatch_array, arraySendO, hg, hlen, evalBinOp, liftE, intBinOp]
    by_cases hz : ys.length % n = 0
    · have hJs' : J (sliceLen ys.length n) { env := st.env, out := s'.out, heap := s'.heap, frames := F } := by
        rw [sliceLen_of_dvd hn hz]; simpa using hJe _ _ st.env hJs
      have hzz : ¬ (0 : Int) < (ys.length : Int) % (n : Int) := by rw [← Int.natCast_emod]; omega
      simp [hzz, hself]
      exact ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, hUs, hJs'⟩⟩
    · have hpos : 0 < ys.length % n := Nat.pos_of_ne_zero hz
      have hlt : ys.length / n < sliceLen ys.length n := by rw [sliceLen_of_ndvd hn hz]; omega
      have hR : eachSliceR ys n (ys.length / n) s'.heap (.ref "Array" q) := ⟨q, rfl, by rw [hg, slicePart_end hn]⟩
      have hyl : yieldM [Value.ref "Array" q] { mode := c.mode, fuel := c.fuel, blk := some Y }
          { env := E, out := s'.out, heap := s'.heap, frames := F } =
          Y [Value.ref "Array" q] { env := E, out := s'.out, heap := s'.heap, frames := F } :=
        yieldM_run rfl hm _
      have hzz : (0 : Int) < (ys.length : Int) % (n : Int) := by rw [← Int.natCast_emod]; omega
      simp [hzz, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, Env.lookup_of_lookup hr0, hyl]
      rcases hY (ys.length / n) hlt _ _ hJs hUs hR with ⟨v', s3, hY2, he3, hu3, hJ3⟩ | ⟨d, w, s3, hY2, hd, hQ⟩
      · simp at he3
        simp [hY2, he3, hself]
        refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, hUs.trans hu3, ?_⟩⟩
        rw [sliceLen_of_ndvd hn hz]; simpa using hJe _ _ st.env hJ3
      · simp [hY2]
        exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨_, rfl, by simpa using hQ s3.env⟩⟩
  · have hcb : callBlockO (table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
        { c with blk := some B }) (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) =
        (.error (.brkOut d w), popFrameSt (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) s') := by
      simp only [callBlockO]
      erw [hrun]
      simp [Nat.ne_of_lt hd]
    erw [hcb]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ (s'.frames.headD E1)⟩⟩

theorem enumr_each_slice_stopsW {W : Nat → Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#each_slice&") (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hin : PackStopsW (fun j => W j ∨ h.length ≤ j)
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      h ys.length (seqR ys)) :
    PackStopsW W (fun y s => table ms (k + 3) (blockName "Enumerator#each_slice") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) h (sliceLen ys.length n) (eachSliceR ys n) :=
  enumr_each_slice_stopsG (Win := fun _ j => W j ∨ h.length ≤ j) (Rin := fun _ => seqR ys) hms hn hn'
    (fun _ _ h => h) (fun _ _ h => .inl h) (fun _ hq => .inr hq) (fun _ _ _ _ _ hH _ hj => .inr (by omega))
    (fun _ _ _ _ h => h) (fun _ y st J Q _ => hin y st J Q)

/-- **Enumerator の `each_slice(n) { ... }`（中の `%each_pack` が呼び出しの時点のヒープの末尾を守る形）**:
中の `%each_pack` を、ヒープの長さが `L` の状態から呼ぶとき、中のブロックに番地 `L` を書き換えさせなければよい（`reverse_each` の
Enumerator は番地 `L` に作業用の配列を作る）。値を受けるときのヒープは `L` より長い。 -/
theorem enumr_each_slice_stopsL {W : Nat → Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#each_slice&") (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hin : ∀ L, ChunkStopsW (fun j => W j ∨ (h.length ≤ j ∧ j ≠ L))
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L) h ys.length (fun i H v => seqR ys i H v ∧ L < H.length)) :
    PackStopsW W (fun y s => table ms (k + 3) (blockName "Enumerator#each_slice") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) h (sliceLen ys.length n) (eachSliceR ys n) :=
  enumr_each_slice_stopsG hms hn hn' (fun _ _ h => h.imp id And.left) (fun _ _ h => .inl h)
    (fun _ hq => .inr ⟨hq, by omega⟩) (fun _ _ _ _ _ hH ⟨_, hL⟩ hj => .inr ⟨by omega, by omega⟩) (fun _ _ _ _ h => h.1) hin

/-! ## Enumerator を受け手にした `each_slice(n)` の Enumerator の `%each_pack` -/

/-- 番地 `b` の Enumerator が、Enumerator（番地 `a`）の `each_slice(n)` を覚えていれば、その `%each_pack` は、受けた値をそのまま
`yield` するブロックをつけて `a` の `each_slice(n)` を呼ぶ。 -/
theorem enumr_slice_pack_unfold {ms : Methods} {k a b : Nat} {n : Int} {fs : List (String × Value)}
    {c : Ctx} {Y : Blk} {st : St} (hms0 : NoDef ms "Enumerator#%each_pack&") (hf : fieldsGet st.heap b = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a) (hmeth : Env.lookup fs enumrMeth = .sym "each_slice")
    (harg : Env.lookup fs enumrArg = .int n) :
    table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some Y } st =
      blockCallEnd st.env (callBlockO (table ms (k + 3) (blockName "Enumerator#each_slice") [.ref "Enumerator" a, .int n]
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
  have hcs : caseSelect c.mode (Value.sym "each_slice") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 10 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 10 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[10]'_ = enumrCallE true ("each_slice", true, false) from rfl,
    denote_enumrCallE_each_slice _ rfl hf hrecv rfl]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg,
    denoteArgs_cons, denoteArgs_nil, List.lookup]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  rfl

/-- **Enumerator を受け手にした `each_slice(n)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が Enumerator（番地 `a`）の
`each_slice(n)` を覚えていて、`a` の `%each_pack` が値の列 `ys` を順に渡すなら（ブロックが呼び出しの後ろの番地を書き換えてよい形）、
`b` の `%each_pack` は `ys` を `n` 個ずつに分けた区切りを新しい配列にして順に渡す。 -/
theorem enumr_slice_enumr_packStopsW {W : Nat → Prop} {ms : Methods} {k a b n : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Enumerator#each_slice&") (hbW : ¬ W b)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hin : PackStopsW (fun j => W j ∨ h.length ≤ j)
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      h ys.length (seqR ys)) :
    PackStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some y } s)
      h (sliceLen ys.length n) (eachSliceR ys n) :=
  packStopsW_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) (enumr_each_slice_stopsW hms1 hn hn' hin)
    (fun Y st hst => enumr_slice_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth harg) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-- `enumr_slice_enumr_packStopsW` の、`a` の `%each_pack` の約束を呼び出しの時点のヒープの長さ `L` ごとに受け取る形（
`a` が `reverse_each` の Enumerator のとき）。 -/
theorem enumr_slice_enumr_packStopsL {W : Nat → Prop} {ms : Methods} {k a b n : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Enumerator#each_slice&") (hbW : ¬ W b)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hin : ∀ L, ChunkStopsW (fun j => W j ∨ (h.length ≤ j ∧ j ≠ L))
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L) h ys.length (fun i H v => seqR ys i H v ∧ L < H.length)) :
    PackStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some y } s)
      h (sliceLen ys.length n) (eachSliceR ys n) :=
  packStopsW_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) (enumr_each_slice_stopsL hms1 hn hn' hin)
    (fun Y st hst => enumr_slice_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth harg) ⟨rfl, rfl, by simp [enumX, enumY]⟩

theorem builtinEnumTarget_restartable :
    builtinEnumTarget? "Enumerator#%restartable" = some (enumMethod "Enumerator" "%restartable" [] [] enumrRestartableE, false) := by
  kernel_rfl

/-- `%restartable` は、覚えた受け手が Integer なら true を返し、状態を変えない。 -/
theorem restartable_int {ms : Methods} {k a : Nat} {m : Int} {fs : List (String × Value)} {c : Ctx} {st : St}
    (hms : NoDef ms "Enumerator#%restartable") (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .int m) :
    table ms (k + 1) "Enumerator#%restartable" [.ref "Enumerator" a] c st = (.ok (.bool true), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_restartable, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrRestartableE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have r1 : ("Enumerator" ∈ reservedClassNames) = True := by simp; decide
  have r2 : ("Integer" ∈ reservedClassNames) = True := by simp; decide
  simp [enumrRestartableE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, List.lookup, isAM, isAVH, r1, r2,
    isAV, Value.className, classAncestors, objectTail, catchRetO]

/-- **Enumerator を受け手にした `each_slice`・`each_cons`・`reverse_each` の Enumerator の `%next_ok`**: 受け手の Enumerator の `%next_ok` が nil で、`%restartable` が
true なら、nil を返し、状態を変えない（深さの余裕が 1 増える）。 -/
theorem chain_nextOkNil {ms : Methods} {a b d : Nat} {f : String} {fs : List (String × Value)} {h : Heap}
    (hf3 : f = "each_slice" ∨ f = "each_cons" ∨ f = "reverse_each")
    (hms : EnumrFree ms) (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a)
    (hmeth : Env.lookup fs enumrMeth = .sym f)
    (hao : NextOkNilD ms h a d)
    (hres : ∀ k c (st : St), st.heap = h → table ms (k + d + 1) "Enumerator#%restartable" [.ref "Enumerator" a] c st = (.ok (.bool true), st)) :
    NextOkNilD ms h b (d + 1) := by
  refine ⟨PlainRoot.step hf hrecv hao.1, ?_⟩
  intro k c st hh
  subst hh
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%next_ok" (by decide)
  rw [show k + (d + 1) + 1 = (k + d + 1) + 1 by omega, table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_nextOk, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextOkE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have r1 : ("Enumerator" ∈ reservedClassNames) = True := by simp; decide
  have i1 : isAV (Value.ref "Enumerator" a) "Enumerator" = true := by rfl
  have ho := (PlainRoot.step hf hrecv hao.1).ownRun
  simp [enumrNextOkE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, List.lookup, isAM, isAVH, r1, i1,
    denoteArgs_nil, denoteArgs_cons, dispatch_ownRun, selfVal, evalSelf, liftE, ho, Value.truthy]
  rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
  have := hao.2 k c { env := [("self", Value.ref "Enumerator" b)], out := st.out, heap := st.heap, frames := st.frames } rfl
  have hp : patsMatch c.mode (.sym f)
      [CasePat.sym "each_slice", CasePat.sym "each_cons", CasePat.sym "reverse_each"] = .ok true := by
    rcases hf3 with rfl | rfl | rfl <;> cases c.mode <;> rfl
  simp [methodKey, this, List.lookup, hf, hmeth, hp, caseO, pickM, denoteList, denote, rubym, catchRetO]
  have hr := hres k c { env := [("self", Value.ref "Enumerator" b)], out := st.out, heap := st.heap, frames := st.frames } rfl
  simp [ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, hmeth, hp, Except.bind, pickM, rubym, catchRetO, List.lookup, denoteArgs_nil]
  rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
  simp [methodKey, hr, Value.truthy]

/-- `chain_nextOkNil` の `each_slice` の場合。 -/
theorem slice_nextOkNil {ms : Methods} {a b d : Nat} {fs : List (String × Value)} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice")
    (hao : NextOkNilD ms h a d)
    (hres : ∀ k c (st : St), st.heap = h → table ms (k + d + 1) "Enumerator#%restartable" [.ref "Enumerator" a] c st = (.ok (.bool true), st)) :
    NextOkNilD ms h b (d + 1) :=
  chain_nextOkNil (.inl rfl) hms hf hrecv hmeth hao hres

/-! ## `n.times.each_slice(m)` の `next` -/

/-- `n.times.each_slice(m)` の Enumerator（番地 `b`）の `%each_pack` と `%next_ok` は、`next`・`peek` の前提（深さ 2）を満たす。 -/
theorem times_slice_src {ms : Methods} {a b m : Nat} {N : Int} {fsa : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_slice&") (hms2 : NoDef ms "Enumerator#%restartable")
    (hO : EnumObj h b (.ref "Enumerator" a) (.sym "each_slice") (.int m))
    (hfa : fieldsGet h a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N) (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hm : 0 < m) (hm' : m < 2 ^ 62) (hfuel : (timesVals N).length < c.fuel) :
    PackSeqR ms c h b 2 (sliceLen (timesVals N).length m) (eachSliceR (timesVals N) m) ∧ NextOkNilD ms h b 2 := by
  obtain ⟨fs, hf, hrecv, hmeth, harg⟩ := hO
  have hal : a < h.length := fieldsGet_lt hfa
  refine ⟨packSeqR_of_stopsW (fun k => ?_), ?_⟩
  · exact enumr_slice_enumr_packStopsW (k := k) (hms _ (by decide)) hms1 (fun h => h) hf hrecv hmeth harg hm hm'
      (times_packStopsW hms (fun h => h.elim id (by omega)) hfa hra hma hfuel)
  · exact slice_nextOkNil hms hf hrecv hmeth (nextOkNilD_mono (nextOkNilD_of (plain_nextOkNil hms hfa hra rfl rfl rfl rfl)) 1)
      (fun k c st hst => restartable_int (k := k + 1) hms2 (hst ▸ hfa) hra)

/-- **`n.times.each_slice(m)` の `next`**: 番地 `b` の Enumerator が `n.times` の Enumerator（番地 `a`）の `each_slice(m)` を覚え、
次に返す位置が `i`（`peek` で覚えた値がない）で、`i` が区切りの数より小さければ、`next` は `i` 番目の区切り
`[i * m, …, min(i * m + m, n) - 1]` の新しい配列を返し、位置を `i + 1` に進める（ほかの番地は、末尾に足すほかは変えない）。 -/
theorem times_slice_next {ms : Methods} {k a b m i : Nat} {N : Int} {fsa : List (String × Value)} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_slice&") (hms2 : NoDef ms "Enumerator#%restartable")
    (hE : EnumSt st.heap b (.ref "Enumerator" a) (.sym "each_slice") (.int m) i none)
    (hfa : fieldsGet st.heap a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N)
    (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hm : 0 < m) (hm' : m < 2 ^ 62) (hil : i < sliceLen (timesVals N).length m) (hfuel : (timesVals N).length < c.fuel)
    (hmode : c.mode = .cruby ∨ sliceLen (timesVals N).length m < 9223372036854775807) :
    ∃ q t st', table ms (k + 5) "Enumerator#next" [.ref "Enumerator" b] c st = (.ok (.ref "Array" q), st') ∧
      arrGet (st.heap ++ t) q = some (sliceAt (timesVals N) m i) ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumSt st'.heap b (.ref "Enumerator" a) (.sym "each_slice") (.int m) (i + 1) none ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ p, p ≠ b → st'.heap[p]? = (st.heap ++ t)[p]? := by
  obtain ⟨hpack, hok⟩ := times_slice_src hms hms1 hms2 hE.obj hfa hra hma hm hm' hfuel
  obtain ⟨v, t, st', h1, ⟨q, rfl, hq⟩, rest⟩ := enum_next_r (k := k) hms hE hpack hok hil hmode
  exact ⟨q, t, st', h1, hq, rest⟩

/-- **最後まで回った `n.times.each_slice(m)` の `next`**: 位置 `i` が区切りの数以上なら、`next` は StopIteration を起こし、終わった印を立てる。 -/
theorem times_slice_next_end {ms : Methods} {k a b m i : Nat} {N : Int} {fsa : List (String × Value)} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_slice&") (hms2 : NoDef ms "Enumerator#%restartable")
    (hE : EnumSt st.heap b (.ref "Enumerator" a) (.sym "each_slice") (.int m) i none)
    (hfa : fieldsGet st.heap a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N)
    (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hm : 0 < m) (hm' : m < 2 ^ 62) (hil : sliceLen (timesVals N).length m ≤ i) (hfuel : (timesVals N).length < c.fuel)
    (hmode : c.mode = .cruby ∨ sliceLen (timesVals N).length m < 9223372036854775807) :
    ∃ t res st', table ms (k + 5) "Enumerator#next" [.ref "Enumerator" b] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumDone st'.heap b (.ref "Enumerator" a) (.sym "each_slice") (.int m) ∧ enumResultOf st'.heap b = res ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ p, p ≠ b → st'.heap[p]? = (st.heap ++ t)[p]? := by
  obtain ⟨hpack, hok⟩ := times_slice_src hms hms1 hms2 hE.obj hfa hra hma hm hm' hfuel
  exact enum_next_end_r (k := k) hms hE hpack hok hil hmode

end SpinelSem
