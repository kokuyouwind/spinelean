import SpinelSem.EnumNextLemmas
import SpinelSem.ReturnLemmas

/-!
# Enumerator#next・peek・rewind の一般の仕様（覚えたメソッドによらない形）と Range の Enumerator

docs/decisions/2026-12-03-enumerator-peek-range.md。`arr_enum_next` は組み込みの配列の `each` の Enumerator だけだった。
`next` が使うのは「`%each_pack` が値の列 `ys` を順にブロックに渡す」（`PackSeq`）と「`%next_ok` が nil を返す」（`NextOkNil`）の
2つだけなので、それを前提にした一般の仕様を示し、配列と Range の Enumerator に当てはめる。

- `EnumSt h a r m g i pk`: 番地 `a` の Enumerator が、レシーバ `r` のメソッド `m`（引数 `g`）を覚え、次に返す位置が `i`。
  `pk` は `peek` で覚えた値（なければ `none`）
- `enum_next`・`enum_next_end`: 覚えた値がなければ、`next` は `ys[i]` を返して位置を進めるか、StopIteration で終わった印を立てる
- `enum_peek`・`enum_peek_end`: `peek` は `ys[i]` を返して覚える（位置は進めない）か、StopIteration
- `enum_peek_peeked`・`enum_next_peeked`: 覚えた値があれば、`peek` はそれを返して何も変えず、`next` はそれを返して位置を進める
- `enum_next_done`: 終わった印があれば `next`・`peek` は StopIteration のまま
- `enum_rewind`: `rewind` は位置を 0 に戻し、覚えた値と終わった印を消して self を返す
- 当てはめ: 配列（`arr_packSeq`・`arr_nextOkNil`）と Range（`range_packSeq`・`range_nextOkNil`・`range_each_enumr`）
-/

namespace SpinelSem


/-- メソッド表 `ms` が名前 `f` を定義していない。 -/
def NoDef (ms : Methods) (f : String) : Prop :=
  ms.find? f = none ∧ blockTarget? ms f = none ∧ procArgTarget? ms f = none

/-- **番地 `a` の Enumerator の値の列**: ヒープが `h` のとき、`%each_pack`（ブロックつき）は値の列 `ys` を順にブロックに渡す。
ブロックが不変条件 `J i` を `J (i + 1)` に進めるなら正常に終わり、`break` で抜けるならその失敗で終わる（
`arr_enum_pack_stops` の形）。 -/
def PackSeq (ms : Methods) (c : Ctx) (h : Heap) (a : Nat) (ys : List Value) : Prop :=
  ∀ (k : Nat) (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), st.heap = h →
    (∀ i s (e : Env), J i s → J i { s with env := e }) → J 0 st →
    (∀ i (hi : i < ys.length) s, J i s → s.heap = h →
      (∃ v' s', y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.heap = s.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [ys[i]] s = (.error (.brkOut d w), s') ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E })) →
    ∃ r s', table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ s'.heap = st.heap ∧ J ys.length s') ∨ (∃ e, r = .error e ∧ Q e s'))

/-- 番地 `a` の Enumerator の受け手をたどった、もとの値が、オブジェクトでも Set・Hash などでもない（`next` を `enumrRunE` で回し直さない）。
もとが配列なら、覚えたメソッドは配列を変えるものでも `chunk` の仲間でもない（docs/decisions/2026-12-29-blockless-enumerable.md）。 -/
def PlainRoot (h : Heap) (a : Nat) : Prop :=
  ∀ n v k f, enumrRoot? h n a = some (v, k, f) →
    (∀ c gs, v ≠ .obj c gs) ∧
    ∀ c b, v = .ref c b → c = "Array" ∧ f ∉ enumrChangeNames ∧ f ∉ ["%chunk_y", "%chunk_while_y", "%slice_when_y"]

theorem PlainRoot.ownRun {h : Heap} {a : Nat} (hp : PlainRoot h a) : enumrOwnRun h a = false := by
  unfold enumrOwnRun
  cases hr : enumrRoot? h h.length a with
  | none => rfl
  | some r =>
    obtain ⟨v, k, f⟩ := r
    obtain ⟨h1, h2⟩ := hp _ _ _ _ hr
    cases v with
    | obj c gs => exact absurd rfl (h1 c gs)
    | ref c b =>
      obtain ⟨rfl, h3, h4⟩ := h2 c b rfl
      have hb : builtinClassNames.contains "Array" = true := by decide
      have e3 : enumrChangeNames.contains f = false := by simpa using h3
      have e4 : ["%chunk_y", "%chunk_while_y", "%slice_when_y"].contains f = false := by simpa using h4
      have e5 : ["Hash", "Set", "Enumerator::Chain", "Enumerator::Product"].contains "Array" = false := by decide
      simp only [e3, e4, e5, hb, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false]
      cases h[b]? with
      | none => rfl
      | some o => cases o <;> first | rfl | (rename_i o' _; cases o' <;> rfl)
    | _ => rfl

theorem recv_lookup {fs : List (String × Value)} {v : Value} (hrecv : Env.lookup fs enumrRecv = v) :
    (List.lookup "@%recv" fs).getD .nil = v := by
  rw [env_lookup_eq] at hrecv; exact hrecv

/-- 受け手が Enumerator でない Enumerator の `PlainRoot`。 -/
theorem PlainRoot.base {h : Heap} {a : Nat} {v : Value} {fs : List (String × Value)}
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = v) (hv : ∀ c gs, v ≠ .obj c gs)
    (hr : ∀ c b, v = .ref c b → c = "Array" ∧ ∃ f, Env.lookup fs enumrMeth = .sym f ∧ f ∉ enumrChangeNames ∧
      f ∉ ["%chunk_y", "%chunk_while_y", "%slice_when_y"]) : PlainRoot h a := by
  intro n w k f hroot
  have hF : fieldsGetF h a = some fs := by simp only [fieldsGetF, hf]
  have hrecv := recv_lookup hrecv
  cases n with
  | zero => simp [enumrRoot?] at hroot
  | succ n =>
    simp only [enumrRoot?, hF] at hroot
    cases hl : List.lookup "@%recv" fs with
    | none => simp [hl] at hroot
    | some u =>
      obtain rfl : u = v := by simpa [hl] using hrecv
      rw [hl] at hroot
      cases hm : List.lookup "@%meth" fs with
      | none =>
        rw [hm] at hroot
        cases u with
        | ref c b => obtain ⟨rfl, -⟩ := hr c b rfl; simp at hroot
        | _ => simp at hroot
      | some m =>
        rw [hm] at hroot
        have hroot' : ∃ g, m = .sym g ∧ w = u ∧ f = g := by
          cases u with
          | ref c b =>
            obtain ⟨rfl, -⟩ := hr c b rfl
            cases m <;> simp at hroot
            exact ⟨_, rfl, hroot.1.symm, hroot.2.2.symm⟩
          | _ =>
            cases m <;> simp at hroot
            exact ⟨_, rfl, hroot.1.symm, hroot.2.2.symm⟩
        obtain ⟨g, rfl, rfl, rfl⟩ := hroot'
        refine ⟨hv, fun c b hc => ?_⟩
        obtain ⟨h1, g, h2, h3⟩ := hr c b hc
        rw [env_lookup_eq] at h2
        change (List.lookup "@%meth" fs).getD .nil = _ at h2
        rw [hm] at h2
        obtain rfl : f = g := by simpa using h2
        exact ⟨h1, h3⟩

/-- 受け手の Enumerator が `PlainRoot` なら、重ねた Enumerator も `PlainRoot`。 -/
theorem PlainRoot.step {h : Heap} {a b : Nat} {fs : List (String × Value)}
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b) (hb : PlainRoot h b) :
    PlainRoot h a := by
  intro n w k f hroot
  have hF : fieldsGetF h a = some fs := by simp only [fieldsGetF, hf]
  have hrecv := recv_lookup hrecv
  cases n with
  | zero => simp [enumrRoot?] at hroot
  | succ n =>
    simp only [enumrRoot?, hF] at hroot
    cases hl : List.lookup "@%recv" fs with
    | none => simp [hl] at hrecv
    | some u =>
      obtain rfl : u = .ref "Enumerator" b := by simpa [hl] using hrecv
      rw [hl] at hroot
      cases hm : enumrRoot? h n b with
      | none => simp [hm] at hroot
      | some r =>
        obtain ⟨v, j, g⟩ := r
        simp [hm] at hroot
        obtain ⟨rfl, -, rfl⟩ := hroot
        exact hb _ _ _ _ hm

/-- ヒープが `h` のとき、番地 `a` の Enumerator の `%next_ok`（`next` を意味論で扱えるかの検査）は nil を返し、状態を変えない。
もとの値は `next` を初めから回し直すもの（Set・Hash・オブジェクト）ではない（`PlainRoot`）。 -/
def NextOkNil (ms : Methods) (h : Heap) (a : Nat) : Prop :=
  PlainRoot h a ∧
  ∀ k c (st : St), st.heap = h → table ms (k + 1) "Enumerator#%next_ok" [.ref "Enumerator" a] c st = (.ok .nil, st)

/-- **Enumerator の状態**: 番地 `a` の Enumerator が、レシーバ `r` のメソッド `m`（引数 `g`）を覚え、次に返す位置が `i`、
終わった印がない。`pk` が `some v` なら `peek` で `v` を覚えている。作ったばかりの Enumerator は位置が nil なので、`i = 0` なら nil でもよい。 -/
def EnumSt (h : Heap) (a : Nat) (r m g : Value) (i : Nat) (pk : Option Value) : Prop :=
  ∃ fs, fieldsGet h a = some fs ∧ Env.lookup fs enumrRecv = r ∧ Env.lookup fs enumrMeth = m ∧ Env.lookup fs enumrArg = g ∧
    (Env.lookup fs enumrPos = .int i ∨ (i = 0 ∧ Env.lookup fs enumrPos = .nil)) ∧ (Env.lookup fs enumrDone).truthy = false ∧
    (match pk with
     | none => (Env.lookup fs enumrHasPeek).truthy = false
     | some v => Env.lookup fs enumrHasPeek = .bool true ∧ Env.lookup fs enumrPeek = v)

/-- **終わった Enumerator**: 番地 `a` の Enumerator が、レシーバ `r` のメソッド `m`（引数 `g`）を覚え、終わった印が立っている。 -/
def EnumDone (h : Heap) (a : Nat) (r m g : Value) : Prop :=
  ∃ fs, fieldsGet h a = some fs ∧ Env.lookup fs enumrRecv = r ∧ Env.lookup fs enumrMeth = m ∧ Env.lookup fs enumrArg = g ∧
    (Env.lookup fs enumrDone).truthy = true

/-- 番地 `a` の Enumerator が覚えた StopIteration の `result`（`@%result`）。 -/
def enumResultOf (h : Heap) (a : Nat) : Value :=
  match fieldsGet h a with
  | some fs => Env.lookup fs enumrResult
  | none => .nil

/-- `next` の中心（一般の形）: `%each_pack` を回し直し、`i` 番目の値で止まる。 -/
theorem enum_scan {ms : Methods} {k a i : Nat} {ys : List Value} {c : Ctx} {st : St}
    (hpack : PackSeq ms c st.heap a ys) (hi : i < ys.length) (hfits : ∀ n : Nat, n ≤ ys.length → Fits c.mode (n : Int)) :
    ∃ E, sendBlock (table ms (k + 2)) (.ref "Enumerator" a) "%each_pack" []
        (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) enumrScanBody)) c
        { env := [(enumR, .nil), (enumF, .bool false), (enumI, .int 0), (enumrK, .int i), (selfKey, .ref "Enumerator" a)],
          out := st.out, heap := st.heap, frames := st.frames } =
        (.ok .nil, { env := E, out := st.out, heap := st.heap, frames := st.frames }) ∧
      List.lookup enumF E = some (.bool true) ∧ List.lookup enumR E = some ys[i] ∧
      List.lookup selfKey E = some (.ref "Enumerator" a) ∧ List.lookup ctorKey E = none := by
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  generalize hY : yieldBlkO _ _ _ = Y
  let E0 : Env := [(enumR, .nil), (enumF, .bool false), (enumI, .int 0), (enumrK, .int i), (selfKey, .ref "Enumerator" a)]
  let S1 : St := { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames }
  let J : Nat → St → Prop := fun j s => j ≤ i ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
    List.lookup enumI E = some (.int j) ∧ List.lookup enumrK E = some (.int i) ∧ List.lookup enumF E = some (.bool false) ∧
    List.lookup selfKey E = some (.ref "Enumerator" a) ∧ List.lookup ctorKey E = none ∧
    List.lookup enumX E = none ∧ List.lookup enumY E = none ∧ List.lookup cmpVar E = none
  let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧
    ∃ E, s.frames = E :: st.frames ∧ List.lookup enumF E = some (.bool true) ∧ List.lookup enumR E = some ys[i] ∧
      List.lookup selfKey E = some (.ref "Enumerator" a) ∧ List.lookup ctorKey E = none
  obtain ⟨r, s', hcall, hcase⟩ := hpack k Y S1 J Q rfl
    (fun j s e h => h) ⟨Nat.zero_le _, rfl, E0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by
    intro j hj s ⟨hji, hso, E, hsf, hI, hK, hF, hS, hC, hX, hYv, hCv⟩ hsh
    subst hY
    rw [yieldBlkO_cons hsf]
    simp only [enumI, enumX, enumrK, enumF, enumY, cmpVar, selfKey, ctorKey] at hI hK hF hS hC hX hYv hCv
    have hfj : Fits c.mode ((j : Int) + 1) := by have := hfits (j + 1) (by omega); simpa using this
    by_cases hji' : j = i
    · subst hji'
      right
      simp [blockM, yieldArgs_one, bindParams, enumrScanBody, denote, rubym, lookup_set_ite, env_lookup_eq, hI, hK,
        enumI, enumX, enumrK, enumF, enumR, enumY, cmpVar, evalBinOp_eq, binop, binopO, breakM, RubyM.throw]
      refine ⟨_, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, fun _ => ⟨rfl, hsh, hso, _, rfl, ?_, ?_, ?_, ?_⟩⟩ <;>
        simp only [restoreVars, hX, hYv, hCv, enumF, enumR, selfKey, ctorKey] <;>
        simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hS, hC]
    · left
      simp [blockM, yieldArgs_one, bindParams, enumrScanBody, denote, rubym, lookup_set_ite, env_lookup_eq, hI, hK,
        enumI, enumX, enumrK, enumF, enumR, enumY, cmpVar, evalBinOp_eq, binop, binopO,  
        evalBinOp_add hfj]
      have hne : ¬ ((j : Int) = i) := by omega
      simp only [hne, ite_false, retToO, handleO, excO]
      refine ⟨_, _, rfl, rfl, rfl, by omega, hso, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [restoreVars, hX, hYv, hCv, enumF, enumI, enumrK, enumX, enumY, cmpVar, selfKey, ctorKey] <;>
        simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hS, hC, hK, hF]
      done)
  rcases hcase with ⟨v', rfl, -, -, hJn⟩ | ⟨e, rfl, he, hsh, hso, E, hsf, hF, hR, hS, hC⟩
  · exact absurd hJn.1 (by omega)
  · subst he
    refine ⟨E, ?_, hF, hR, hS, hC⟩
    have hcall' : table ms (k + 2) (blockName (methodKey "Enumerator" "%each_pack")) [.ref "Enumerator" a]
        { c with blk := some Y } S1 = (.error (.brkOut st.frames.length .nil), s') := hcall
    simp only [callBlockO]
    rw [hcall']
    simp [popFrameO, hsf, hsh, hso]

/-- `next` の中心（最後まで回った形、一般の形）: 位置 `i` が長さ以上なら、`%each_pack` は止まらずに回りきり、`%f` は false のまま。 -/
theorem enum_scan_end {ms : Methods} {k a i : Nat} {ys : List Value} {c : Ctx} {st : St}
    (hpack : PackSeq ms c st.heap a ys) (hi : ys.length ≤ i) (hfits : ∀ n : Nat, n ≤ ys.length → Fits c.mode (n : Int)) :
    ∃ E v, sendBlock (table ms (k + 2)) (.ref "Enumerator" a) "%each_pack" []
        (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) enumrScanBody)) c
        { env := [(enumR, .nil), (enumF, .bool false), (enumI, .int 0), (enumrK, .int i), (selfKey, .ref "Enumerator" a)],
          out := st.out, heap := st.heap, frames := st.frames } =
        (.ok v, { env := E, out := st.out, heap := st.heap, frames := st.frames }) ∧
      List.lookup enumF E = some (.bool false) ∧
      List.lookup selfKey E = some (.ref "Enumerator" a) ∧ List.lookup ctorKey E = none := by
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  generalize hY : yieldBlkO _ _ _ = Y
  let E0 : Env := [(enumR, .nil), (enumF, .bool false), (enumI, .int 0), (enumrK, .int i), (selfKey, .ref "Enumerator" a)]
  let S1 : St := { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames }
  let J : Nat → St → Prop := fun j s => j ≤ ys.length ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
    List.lookup enumI E = some (.int j) ∧ List.lookup enumrK E = some (.int i) ∧ List.lookup enumF E = some (.bool false) ∧
    List.lookup selfKey E = some (.ref "Enumerator" a) ∧ List.lookup ctorKey E = none ∧
    List.lookup enumX E = none ∧ List.lookup enumY E = none ∧ List.lookup cmpVar E = none
  let Q : Error → St → Prop := fun _ _ => False
  obtain ⟨r, s', hcall, hcase⟩ := hpack k Y S1 J Q rfl
    (fun j s e h => h) ⟨Nat.zero_le _, rfl, E0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by
    intro j hj s ⟨hji, hso, E, hsf, hI, hK, hF, hS, hC, hX, hYv, hCv⟩ hsh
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
    refine ⟨_, _, rfl, rfl, rfl, by omega, hso, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [restoreVars, hX, hYv, hCv, enumF, enumI, enumrK, enumX, enumY, cmpVar, selfKey, ctorKey] <;>
      simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hS, hC, hK, hF]
    done)
  rcases hcase with ⟨v', rfl, hse, hsh, hJn⟩ | ⟨e, rfl, he, -⟩
  · obtain ⟨-, hso, E, hsf, -, -, hF, hS, hC, -⟩ := hJn
    refine ⟨E, v', ?_, hF, hS, hC⟩
    have hcall' : table ms (k + 2) (blockName (methodKey "Enumerator" "%each_pack")) [.ref "Enumerator" a]
        { c with blk := some Y } S1 = (.ok v', s') := hcall
    simp only [callBlockO]
    rw [hcall']
    simp [popFrameO, hsf, hsh, hso, S1]

/-- `EnumSt` の位置の場合分け（`@%pos` が `i`、または `i = 0` で nil）を、`orOp` を読む形にする。 -/
theorem fits_of_hm {m : IntMode} {ys : List Value} (hm : m = .cruby ∨ ys.length < 9223372036854775807) :
    ∀ n : Nat, n ≤ ys.length → Fits m (n : Int) := fun n hn =>
  fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)

/-- **`next` の一般の仕様**: 覚えた値がなく、位置 `i` が値の列の長さより小さければ、`next` は `ys[i]` を返し、位置を `i + 1` に進める。
ローカル変数・出力・積んだ変数は変えず、ヒープは Enumerator の番地 `a` だけを書き換える（覚えたレシーバ・メソッド・引数はそのまま）。 -/
theorem enum_next {ms : Methods} {k a i : Nat} {r m g : Value} {ys : List Value} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hE : EnumSt st.heap a r m g i none) (hpack : PackSeq ms c st.heap a ys) (hok : NextOkNil ms st.heap a)
    (hi : i < ys.length) (hm : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ∃ st', table ms (k + 3) "Enumerator#next" [.ref "Enumerator" a] c st = (.ok ys[i], st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧ EnumSt st'.heap a r m g (i + 1) none ∧
      st'.heap.length = st.heap.length ∧ ∀ q, q ≠ a → st'.heap[q]? = st.heap[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, harg, hpos, hdone, hpeek⟩ := hE
  simp only at hpeek
  have hfits := fits_of_hm hm
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#next" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_next, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hok := hok.2 (k + 1) c { env := [(selfKey, Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } rfl
  simp only [selfKey, show k + 1 + 1 = k + 2 from rfl] at hok
  obtain ⟨E, hscan, hF, hR, hS, hC⟩ := enum_scan (k := k) (st := st) hpack hi hfits
  simp [enumrScanBody, denote, rubym, enumX, enumY, enumI, enumF, enumR, enumrK, cmpVar, selfKey] at hscan hF hR hS
  simp only [ctorKey] at hC
  have hEf : E.lookup "%f" = .bool true := by simp [env_lookup_eq, hF]
  have hEr : E.lookup "%r" = ys[i] := by simp [env_lookup_eq, hR]
  have hal := fieldsGet_lt hf
  rcases hpos with hp | ⟨rfl, hp⟩
  · simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, show (Value.int (i : Int)).truthy = true from rfl,
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, lookup_filter2, env_lookup_filter1, ivarSet, ivarSetO, curRef, ctorKey, selfKey, hC, hS, hf, hEf, List.lookup, enumV, St.setHeap, fieldsGet_set_self hal]
    have hfi : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
    have hp' : Env.lookup fs "@%pos" = .int i := hp
    simp [lookup_filter2, env_lookup_set_ite, enumrHasPeek, enumrPeek, enumrPos, hp', binop_int, liftE_ok, evalBinOp_add hfi,
      show (Value.int (i : Int)).truthy = true from rfl,  
      List.lookup, hC, hS, fieldsGet_set_self hal]
    refine ⟨_, ⟨by simp [Env.lookup, List.lookup, lookup_filter1, hR], rfl⟩, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by simp, fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek] at hrecv hmeth harg hdone ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg, hdone]
  · simp only [Int.natCast_zero] at hscan
    simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, 
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, lookup_filter2, env_lookup_filter1, ivarSet, ivarSetO, curRef, ctorKey, selfKey, hC, hS, hf, hEf, List.lookup, enumV, St.setHeap, fieldsGet_set_self hal]
    have hfi : Fits c.mode ((0 : Int) + 1) := by have := hfits 1 (by omega); simpa using this
    have hp' : Env.lookup fs "@%pos" = .nil := hp
    simp [lookup_filter2, env_lookup_set_ite, enumrHasPeek, enumrPeek, enumrPos, hp', binop_int, liftE_ok, evalBinOp_add hfi, 
      List.lookup, hC, hS, fieldsGet_set_self hal]
    refine ⟨_, ⟨by simp [Env.lookup, List.lookup, lookup_filter1, hR], rfl⟩, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by simp, fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek] at hrecv hmeth harg hdone ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg, hdone]

/-- **最後まで回った `next`**（一般の形）: 覚えた値がなく、位置 `i` が値の列の長さ以上なら、`next` は StopIteration
（"iteration reached an end"）で、終わった印を立てる。ヒープは Enumerator の番地 `a` だけを書き換える。 -/
theorem enum_next_end {ms : Methods} {k a i : Nat} {r m g : Value} {ys : List Value} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hE : EnumSt st.heap a r m g i none) (hpack : PackSeq ms c st.heap a ys) (hok : NextOkNil ms st.heap a)
    (hi : ys.length ≤ i) (hm : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ∃ res st', table ms (k + 3) "Enumerator#next" [.ref "Enumerator" a] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧ EnumDone st'.heap a r m g ∧
      enumResultOf st'.heap a = res ∧
      st'.heap.length = st.heap.length ∧ ∀ q, q ≠ a → st'.heap[q]? = st.heap[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, harg, hpos, hdone, hpeek⟩ := hE
  simp only at hpeek
  have hfits := fits_of_hm hm
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#next" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_next, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hok := hok.2 (k + 1) c { env := [(selfKey, Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } rfl
  simp only [selfKey, show k + 1 + 1 = k + 2 from rfl] at hok
  obtain ⟨E, v, hscan, hF, hS, hC⟩ := enum_scan_end (k := k) (st := st) hpack hi hfits
  simp [enumrScanBody, denote, rubym, enumX, enumY, enumI, enumF, enumR, enumrK, cmpVar, selfKey] at hscan hF hS
  simp only [ctorKey] at hC
  have hEf : E.lookup "%f" = .bool false := by simp [env_lookup_eq, hF]
  have hal := fieldsGet_lt hf
  rcases hpos with hp | ⟨rfl, hp⟩
  · simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, show (Value.int (i : Int)).truthy = true from rfl,
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, env_lookup_filter1, ivarSet, ivarSetO, ivar, ivarO, curRef, ctorKey, selfKey, hC, hS, hf, List.lookup, enumV, hEf,
      St.setHeap, fieldsGet_set_self hal, stopIterRE, strLit, evalStr, denote, rubym, denoteArgs_cons,
      denoteArgs_nil, evalSend_stop_iteration, liftE]
    refine ⟨v, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_⟩,
      by simp [enumResultOf, fieldsGet_set_self hal, env_lookup_set_ite, enumrResult], by simp,
      fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrDone] at hrecv hmeth harg ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg]
  · simp only [Int.natCast_zero] at hscan
    simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, 
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, env_lookup_filter1, ivarSet, ivarSetO, ivar, ivarO, curRef, ctorKey, selfKey, hC, hS, hf, List.lookup, enumV, hEf,
      St.setHeap, fieldsGet_set_self hal, stopIterRE, strLit, evalStr, denote, rubym, denoteArgs_cons,
      denoteArgs_nil, evalSend_stop_iteration, liftE]
    refine ⟨v, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_⟩,
      by simp [enumResultOf, fieldsGet_set_self hal, env_lookup_set_ite, enumrResult], by simp,
      fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrDone] at hrecv hmeth harg ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg]

theorem builtinEnumTarget_peek :
    builtinEnumTarget? "Enumerator#peek" = some (enumMethod "Enumerator" "peek" [] [] enumrFetchE, false) := by
  kernel_rfl

/-- **`peek` の一般の仕様**: 覚えた値がなく、位置 `i` が値の列の長さより小さければ、`peek` は `ys[i]` を返して覚える（位置は進めない）。 -/
theorem enum_peek {ms : Methods} {k a i : Nat} {r m g : Value} {ys : List Value} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hE : EnumSt st.heap a r m g i none) (hpack : PackSeq ms c st.heap a ys) (hok : NextOkNil ms st.heap a)
    (hi : i < ys.length) (hm : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ∃ st', table ms (k + 3) "Enumerator#peek" [.ref "Enumerator" a] c st = (.ok ys[i], st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧ EnumSt st'.heap a r m g i (some ys[i]) ∧
      st'.heap.length = st.heap.length ∧ ∀ q, q ≠ a → st'.heap[q]? = st.heap[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, harg, hpos, hdone, hpeek⟩ := hE
  simp only at hpeek
  have hfits := fits_of_hm hm
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#peek" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_peek, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrFetchE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hok := hok.2 (k + 1) c { env := [(selfKey, Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } rfl
  simp only [selfKey, show k + 1 + 1 = k + 2 from rfl] at hok
  obtain ⟨E, hscan, hF, hR, hS, hC⟩ := enum_scan (k := k) (st := st) hpack hi hfits
  simp [enumrScanBody, denote, rubym, enumX, enumY, enumI, enumF, enumR, enumrK, cmpVar, selfKey] at hscan hF hR hS
  simp only [ctorKey] at hC
  have hEf : E.lookup "%f" = .bool true := by simp [env_lookup_eq, hF]
  have hEr : E.lookup "%r" = ys[i] := by simp [env_lookup_eq, hR]
  have hal := fieldsGet_lt hf
  have hEr2 : Env.lookup (("%res", Value.nil) :: List.filter (fun x => x.fst != "%res") E) "%r" = ys[i] := by
    simp [Env.lookup, List.lookup, lookup_filter1, hR]
  rcases hpos with hp | ⟨rfl, hp⟩
  · simp [enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, show (Value.int (i : Int)).truthy = true from rfl,
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, env_lookup_filter1, ivarSet, ivarSetO, curRef, ctorKey, selfKey, hC, hS, hf, hEf, hEr2, List.lookup, St.setHeap, fieldsGet_set_self hal]
    refine ⟨⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, enumrPeek] at hrecv hmeth harg hdone hp ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg, hdone, hp]
  · simp only [Int.natCast_zero] at hscan
    simp [enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, 
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, env_lookup_filter1, ivarSet, ivarSetO, curRef, ctorKey, selfKey, hC, hS, hf, hEf, hEr2, List.lookup, St.setHeap, fieldsGet_set_self hal]
    refine ⟨⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, enumrPeek] at hrecv hmeth harg hdone hp ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg, hdone, hp]

/-- **最後まで回った `peek`**: 覚えた値がなく、位置 `i` が値の列の長さ以上なら、`peek` は StopIteration で、終わった印を立てる。 -/
theorem enum_peek_end {ms : Methods} {k a i : Nat} {r m g : Value} {ys : List Value} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hE : EnumSt st.heap a r m g i none) (hpack : PackSeq ms c st.heap a ys) (hok : NextOkNil ms st.heap a)
    (hi : ys.length ≤ i) (hm : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ∃ res st', table ms (k + 3) "Enumerator#peek" [.ref "Enumerator" a] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧ EnumDone st'.heap a r m g ∧
      enumResultOf st'.heap a = res ∧
      st'.heap.length = st.heap.length ∧ ∀ q, q ≠ a → st'.heap[q]? = st.heap[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, harg, hpos, hdone, hpeek⟩ := hE
  simp only at hpeek
  have hfits := fits_of_hm hm
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#peek" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_peek, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrFetchE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hok := hok.2 (k + 1) c { env := [(selfKey, Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } rfl
  simp only [selfKey, show k + 1 + 1 = k + 2 from rfl] at hok
  obtain ⟨E, v, hscan, hF, hS, hC⟩ := enum_scan_end (k := k) (st := st) hpack hi hfits
  simp [enumrScanBody, denote, rubym, enumX, enumY, enumI, enumF, enumR, enumrK, cmpVar, selfKey] at hscan hF hS
  simp only [ctorKey] at hC
  have hEf : E.lookup "%f" = .bool false := by simp [env_lookup_eq, hF]
  have hal := fieldsGet_lt hf
  rcases hpos with hp | ⟨rfl, hp⟩
  · simp [enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, show (Value.int (i : Int)).truthy = true from rfl,
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, env_lookup_filter1, ivarSet, ivarSetO, ivar, ivarO, curRef, ctorKey, selfKey, hC, hS, hf, List.lookup, hEf,
      St.setHeap, fieldsGet_set_self hal, stopIterRE, strLit, evalStr, denote, rubym, denoteArgs_cons,
      denoteArgs_nil, evalSend_stop_iteration, liftE]
    refine ⟨v, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_⟩,
      by simp [enumResultOf, fieldsGet_set_self hal, env_lookup_set_ite, enumrResult], by simp,
      fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrDone] at hrecv hmeth harg ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg]
  · simp only [Int.natCast_zero] at hscan
    simp [enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, 
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, env_lookup_filter1, ivarSet, ivarSetO, ivar, ivarO, curRef, ctorKey, selfKey, hC, hS, hf, List.lookup, hEf,
      St.setHeap, fieldsGet_set_self hal, stopIterRE, strLit, evalStr, denote, rubym, denoteArgs_cons,
      denoteArgs_nil, evalSend_stop_iteration, liftE]
    refine ⟨v, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_⟩,
      by simp [enumResultOf, fieldsGet_set_self hal, env_lookup_set_ite, enumrResult], by simp,
      fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrDone] at hrecv hmeth harg ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg]

theorem fits_zero' (m : IntMode) : Fits m 0 := fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩)

/-- **覚えた値のある `peek`**: `peek` で `v` を覚えていれば、`peek` は `v` を返し、状態を変えない。 -/
theorem enum_peek_peeked {ms : Methods} {k a i : Nat} {r m g v : Value} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hE : EnumSt st.heap a r m g i (some v)) (hok : NextOkNil ms st.heap a) :
    table ms (k + 3) "Enumerator#peek" [.ref "Enumerator" a] c st = (.ok v, st) := by
  obtain ⟨fs, hf, hrecv, hmeth, harg, hpos, hdone, hhp, hpv⟩ := hE
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#peek" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_peek, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrFetchE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hok := hok.2 (k + 1) c { env := [(selfKey, Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } rfl
  simp only [selfKey, show k + 1 + 1 = k + 2 from rfl] at hok
  simp only [enumrHasPeek, enumrPeek] at hhp hpv
  simp [enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
    selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hhp, hpv, enumrHasPeek, enumrPeek]

/-- **覚えた値のある `next`**: `peek` で `v` を覚えていれば、`next` は `v` を返し（回し直さない）、位置を `i + 1` に進めて覚えた値を消す。 -/
theorem enum_next_peeked {ms : Methods} {k a i : Nat} {r m g v : Value} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hE : EnumSt st.heap a r m g i (some v)) (hok : NextOkNil ms st.heap a) (hfi : Fits c.mode ((i : Int) + 1)) :
    ∃ st', table ms (k + 3) "Enumerator#next" [.ref "Enumerator" a] c st = (.ok v, st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧ EnumSt st'.heap a r m g (i + 1) none ∧
      st'.heap.length = st.heap.length ∧ ∀ q, q ≠ a → st'.heap[q]? = st.heap[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, harg, hpos, hdone, hhp, hpv⟩ := hE
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#next" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_next, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hok := hok.2 (k + 1) c { env := [(selfKey, Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } rfl
  simp only [selfKey, show k + 1 + 1 = k + 2 from rfl] at hok
  simp only [enumrHasPeek, enumrPeek] at hhp hpv
  have hal := fieldsGet_lt hf
  rcases hpos with hp | ⟨rfl, hp⟩
  · simp only [enumrPos] at hp
    simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hhp, hpv, enumrHasPeek, enumrPeek, enumV, Env.set, List.filter]
    simp [ivarSet, ivarSetO, curRef, ctorKey, selfKey, hf, List.lookup, St.setHeap, fieldsGet_set_self hal,
      env_lookup_set_ite, enumrPos, hp, show (Value.int (i : Int)).truthy = true from rfl, binop_int, liftE_ok, evalBinOp_add hfi]
    refine ⟨_, ⟨by simp [Env.lookup, List.lookup], rfl⟩, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by simp, fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek] at hrecv hmeth harg hdone ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg, hdone]
  · simp only [enumrPos] at hp
    simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hhp, hpv, enumrHasPeek, enumrPeek, enumV, Env.set, List.filter]
    simp [ivarSet, ivarSetO, curRef, ctorKey, selfKey, hf, List.lookup, St.setHeap, fieldsGet_set_self hal,
      env_lookup_set_ite, enumrPos, hp, binop_int, liftE_ok, evalBinOp_add (show Fits c.mode ((0 : Int) + 1) by simpa using hfi)]
    refine ⟨_, ⟨by simp [Env.lookup, List.lookup], rfl⟩, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by simp, fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek] at hrecv hmeth harg hdone ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg, hdone]

/-- **終わった Enumerator の `next`**: 終わった印があれば、`next` は StopIteration のまま（状態を変えない）。 -/
theorem enum_next_done {ms : Methods} {k a : Nat} {r m g : Value} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hD : EnumDone st.heap a r m g) (hok : NextOkNil ms st.heap a) :
    table ms (k + 3) "Enumerator#next" [.ref "Enumerator" a] c st =
      (.error (.exc "StopIteration" "iteration reached an end" (enumResultOf st.heap a)), st) := by
  obtain ⟨fs, hf, -, -, -, hdone⟩ := hD
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#next" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_next, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hok := hok.2 (k + 1) c { env := [(selfKey, Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } rfl
  simp only [selfKey, show k + 1 + 1 = k + 2 from rfl] at hok
  simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
    selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, strLit,
    evalStr, stopIterRE, enumResultOf, enumrResult, denoteArgs_cons, primSendO_stop_iteration]

/-- **終わった Enumerator の `peek`**: 終わった印があれば、`peek` も StopIteration のまま（状態を変えない）。 -/
theorem enum_peek_done {ms : Methods} {k a : Nat} {r m g : Value} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hD : EnumDone st.heap a r m g) (hok : NextOkNil ms st.heap a) :
    table ms (k + 3) "Enumerator#peek" [.ref "Enumerator" a] c st =
      (.error (.exc "StopIteration" "iteration reached an end" (enumResultOf st.heap a)), st) := by
  obtain ⟨fs, hf, -, -, -, hdone⟩ := hD
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#peek" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_peek, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrFetchE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hok := hok.2 (k + 1) c { env := [(selfKey, Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } rfl
  simp only [selfKey, show k + 1 + 1 = k + 2 from rfl] at hok
  simp [enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
    selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, strLit,
    evalStr, stopIterRE, enumResultOf, enumrResult, denoteArgs_cons, primSendO_stop_iteration]

theorem builtinEnumTarget_rewind :
    builtinEnumTarget? "Enumerator#rewind" = some (enumMethod "Enumerator" "rewind" [] [] enumrRewindE, false) := by
  kernel_rfl

/-- 番地 `a` が、レシーバ `r` のメソッド `m`（引数 `g`）を覚えた Enumerator（位置や印は問わない）。 -/
def EnumObj (h : Heap) (a : Nat) (r m g : Value) : Prop :=
  ∃ fs, fieldsGet h a = some fs ∧ Env.lookup fs enumrRecv = r ∧ Env.lookup fs enumrMeth = m ∧ Env.lookup fs enumrArg = g

theorem EnumSt.obj {h : Heap} {a i : Nat} {r m g : Value} {pk : Option Value} (hE : EnumSt h a r m g i pk) :
    EnumObj h a r m g := by
  obtain ⟨fs, hf, h1, h2, h3, -⟩ := hE; exact ⟨fs, hf, h1, h2, h3⟩

theorem EnumDone.obj {h : Heap} {a : Nat} {r m g : Value} (hD : EnumDone h a r m g) : EnumObj h a r m g := by
  obtain ⟨fs, hf, h1, h2, h3, -⟩ := hD; exact ⟨fs, hf, h1, h2, h3⟩

/-- **`rewind` の一般の仕様**: `rewind` は self を返し、Enumerator を位置 0・覚えた値なし・終わった印なしに戻す
（終わった Enumerator も、`peek` で覚えた Enumerator も）。ヒープは Enumerator の番地 `a` だけを書き換える。
受け手 `r` は `rewind` を持たないもの（StringIO・Enumerator の受け手は意味論の対象外。CRuby は受け手の `rewind` も呼ぶ。
docs/decisions/2026-12-21-stringio-unget-enumerator.md） -/
theorem enum_rewind {ms : Methods} {k a : Nat} {r m g : Value} {c : Ctx} {st : St} (hms : NoDef ms "Enumerator#rewind")
    (hO : EnumObj st.heap a r m g) (hr : isAV r "StringIO" = false ∧ isAV r "Enumerator" = false) :
    ∃ st', table ms (k + 1) "Enumerator#rewind" [.ref "Enumerator" a] c st = (.ok (.ref "Enumerator" a), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧ EnumSt st'.heap a r m g 0 none ∧
      st'.heap.length = st.heap.length ∧ ∀ q, q ≠ a → st'.heap[q]? = st.heap[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, harg⟩ := hO
  obtain ⟨h1, h2, h3⟩ := hms
  have hal := fieldsGet_lt hf
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rewind, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrRewindE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have r1 : ("StringIO" ∈ reservedClassNames) = True := by simp; decide
  have r2 : ("Enumerator" ∈ reservedClassNames) = True := by simp; decide
  have hrecv' : Env.lookup fs enumrRecv = r := hrecv
  have r3 : ("String" ∈ reservedClassNames) = True := by simp; decide
  have r4 : ("Array" ∈ reservedClassNames) = True := by simp; decide
  -- 受け手が String か配列なら、`next` の覚えた中身（`@%snap`・`@%snap_len`）も消す
  cases hs : isAV r "String" <;> cases hs' : isAV r "Array" <;>
  · simp [enumrRewindE, denote, rubym, ivar, ivarO, ivarSet, ivarSetO, curRef, ctorKey, selfKey, hf, hrecv', List.lookup,
      St.setHeap, isAM, isAVH, r1, r2, r3, r4, hr.1, hr.2, hs, hs', fieldsGet_set_self hal, lit_run (fits_zero' _), selfVal, evalSelf,
      liftE]
    refine ⟨⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, enumrPeek, enumrSnap, enumrSnapLen, enumrFeedAt,
      enumrLive, enumrHeld, enumrCutAt, enumrCutAcc, enumrCutRewound] at hrecv hmeth harg ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg, Value.truthy]

/-! ## 配列の Enumerator への当てはめ -/

/-- 配列の `each` の Enumerator の `%each_pack` は、配列の要素の列を順に渡す（`arr_enum_pack_stops`）。 -/
theorem arr_packSeq {ms : Methods} {a b : Nat} {fs : List (String × Value)} {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel) :
    PackSeq ms c h a ys := by
  intro k y st J Q hh hJ h0 hy
  subst hh
  exact arr_enum_pack_stops hms y st J Q hf hrecv hmeth ha hfuel hJ h0 hy

theorem arr_nextOkNil {ms : Methods} {a b : Nat} {fs : List (String × Value)} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") : NextOkNil ms h a := by
  refine ⟨PlainRoot.base hf hrecv (by simp) (fun c b hc => ⟨by simp_all, _, hmeth, by decide, by decide⟩), ?_⟩
  intro k c st hh
  subst hh
  exact arr_enum_nextOk hms hf hrecv hmeth

/-- 配列の Enumerator の状態 `EnumObj` から、`next`・`peek` の一般の仕様の前提（`PackSeq`・`NextOkNil`）が出る。 -/
theorem arr_enum_src {ms : Methods} {a b : Nat} {g : Value} {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hO : EnumObj h a (.ref "Array" b) (.sym "each") g) (ha : arrGet h b = some ys)
    (hfuel : ys.length < c.fuel) : PackSeq ms c h a ys ∧ NextOkNil ms h a := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := hO
  exact ⟨arr_packSeq hms hf hrecv hmeth ha hfuel, arr_nextOkNil hms hf hrecv hmeth⟩

/-! ## Range の Enumerator -/

/-- Range `a..b`（`x` なら `a...b`）の要素の列。 -/
def rangeVals (a b : Int) (x : Bool) : List Value := (List.range (rangeLen a b x)).map (fun i : Nat => .int (a + (i : Int)))

@[simp] theorem rangeVals_length (a b : Int) (x : Bool) : (rangeVals a b x).length = rangeLen a b x := by
  simp [rangeVals]

@[simp] theorem rangeVals_getElem (a b : Int) (x : Bool) (i : Nat) (hi : i < (rangeVals a b x).length) :
    (rangeVals a b x)[i] = .int (a + i) := by
  simp [rangeVals]

theorem blockLoop_range_stops {blk : List Value → St → Outcome Value} {a b : Int} {x : Bool}
    (I : Nat → St → Prop) (Q : Error → St → Prop)
    (hstep : ∀ i, i < rangeLen a b x → ∀ s, I i s →
      (∃ v s', blk [.int (a + i)] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [.int (a + i)] s = (.error e, s') ∧ Q e s')) :
    ∀ n i s, rangeLen a b x - i < n → i ≤ rangeLen a b x → I i s →
      (∃ ws s', blockLoop blk (rangeNext a b x) i n s = (.ok ws, s') ∧ I (rangeLen a b x) s') ∨
      (∃ e s', blockLoop blk (rangeNext a b x) i n s = (.error e, s') ∧ Q e s') := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    by_cases hlt : i < rangeLen a b x
    · rcases hstep i hlt s hI with ⟨v, s1, h1, hI1⟩ | ⟨e, s1, h1, hQ⟩
      · rcases ih (i + 1) s1 (by omega) (by omega) hI1 with ⟨ws, s2, h2, hI2⟩ | ⟨e, s2, h2, hQ⟩
        · exact .inl ⟨v :: ws, s2, by simp [blockLoop, rangeNext_lt hlt, h1, h2], hI2⟩
        · exact .inr ⟨e, s2, by simp [blockLoop, rangeNext_lt hlt, h1, h2], hQ⟩
      · exact .inr ⟨e, s1, by simp [blockLoop, rangeNext_lt hlt, h1], hQ⟩
    · have hi' : i = rangeLen a b x := by omega
      subst hi'
      exact .inl ⟨[], s, by simp [blockLoop, rangeNext_ge (Nat.le_refl _)], hI⟩

/-- **途中で止まりうる組み込みの `Range#each`**（`each_arr_stops` の Range 版）。 -/
theorem each_range_stops {blk : List Value → St → Outcome Value} {a b : Int} {x : Bool} {bound : Nat} {st : St}
    (I : Nat → St → Prop) (Q : Error → St → Prop)
    (hstep : ∀ i, i < rangeLen a b x → ∀ s, I i s →
      (∃ v s', blk [.int (a + i)] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [.int (a + i)] s = (.error e, s') ∧ Q e s'))
    (hbound : rangeLen a b x < bound) (h0 : I 0 st) :
    (∃ s', blockSendO mode blk bound (.range a b x) "each" [] st = (.ok (.range a b x), s') ∧ I (rangeLen a b x) s') ∨
    (∃ e s', blockSendO mode blk bound (.range a b x) "each" [] st = (brkResult e, s') ∧ Q e s') := by
  rcases blockLoop_range_stops I Q hstep bound 0 st (by omega) (by omega) h0 with ⟨ws, s', h, hI⟩ | ⟨e, s', h, hQ⟩
  · exact .inl ⟨s', by simp [blockSendO, h], hI⟩
  · refine .inr ⟨e, s', ?_, hQ⟩
    simp only [blockSendO, h]
    cases e <;> rfl

/-- **Range の `each` の Enumerator の `%each_pack`**: Range の要素 `a + i` を順にブロックに渡す。 -/
theorem range_enum_pack_stops {ms : Methods} {k a : Nat} {lo up : Int} {x : Bool} {fs : List (String × Value)} {c : Ctx}
    (hms : EnumrFree ms) (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (hfuel : rangeLen lo up x < c.fuel)
    (hJ : ∀ i s (e : Env), J i s → J i { s with env := e }) (h0 : J 0 st)
    (hy : ∀ i (hi : i < (rangeVals lo up x).length) s, J i s → s.heap = st.heap →
      (∃ v' s', y [(rangeVals lo up x)[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.heap = s.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [(rangeVals lo up x)[i]] s = (.error (.brkOut d w), s') ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E })) :
    ∃ r s', table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ s'.heap = st.heap ∧ J (rangeVals lo up x).length s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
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
  have hcs : caseSelect c.mode (Value.sym "each") ([CasePat.sym "each"] :: List.map (fun k => [CasePat.sym k.fst]) (enumrKinds.tail)) = .ok 0 := by
    cases c.mode <;> rfl
  rw [show enumrKinds = ("each", false, false) :: enumrKinds.tail from rfl]
  simp only [List.map_cons, List.cons_append, enumrCallE_each]
  generalize List.map (enumrCallE true) enumrKinds.tail ++ _ = rest
  generalize List.map (fun k : String × Bool × Bool => [CasePat.sym k.fst]) enumrKinds.tail = pats at hcs ⊢
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth, hcs]
  simp only [denoteList, pickM]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, denoteArgs_nil, List.lookup]
  rw [sendBlock_range]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let c' : Ctx := { mode := c.mode, fuel := c.fuel, blk := some y }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM [enumX] [enumX, enumY] (do let l ← denoteArgs (table ms (k + 1)) [Expr.var enumX]; yieldM l)).run ws c' s
  let I : Nat → St → Prop := fun i s => J i s ∧ s.heap = st.heap ∧ s.env = P0
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ Q e s
  have hstep : ∀ i (hi : i < rangeLen lo up x) s, I i s →
      (∃ v s', blk [.int (lo + i)] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [.int (lo + i)] s = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨hJs, hhs, hes⟩
    have hi' : i < (rangeVals lo up x).length := by simpa using hi
    have hJ1 := hJ i s (P0.set enumX (.int (lo + i))) hJs
    have hmk : List.lookup blockMarker (P0.set enumX (.int (lo + i))) = some (.bool true) := by
      simp [P0, Env.set, List.lookup, blockMarker, enumX]
    have hyi := hy i hi' _ hJ1 hhs
    simp only [rangeVals_getElem] at hyi
    rcases hyi with ⟨v, s', h1, he1, hh1, hJ2⟩ | ⟨d, w, s', h1, hQ⟩
    · left
      refine ⟨v, { s' with env := P0 }, ?_, hJ _ _ _ hJ2, by simp [hh1, hhs], rfl⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
      rw [he1]; simp [P0, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      refine ⟨_, { s' with env := restoreVars s.env [enumX, enumY] s'.env }, ?_, d, w, rfl, hQ _⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
  rcases each_range_stops (mode := c.mode) (bound := c.fuel) (st := { env := P0, out := st.out, heap := st.heap, frames := st.frames })
      I Q' hstep hfuel (show I 0 _ from ⟨hJ 0 st P0 h0, rfl, rfl⟩) with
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

theorem range_packSeq {ms : Methods} {a : Nat} {lo up : Int} {x : Bool} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (hfuel : rangeLen lo up x < c.fuel) :
    PackSeq ms c h a (rangeVals lo up x) := by
  intro k y st J Q hh hJ h0 hy
  subst hh
  exact range_enum_pack_stops hms y st J Q hf hrecv hmeth hfuel hJ h0 hy

theorem dispatch_ownRun (T : Callee) (a : Nat) (c : Ctx) (st : St) :
    dispatch T .nil "%conv" [.str "%own_run", .ref "Enumerator" a] c st = (.ok (.bool (enumrOwnRun st.heap a)), st) := by
  rfl

/-- Range の `each` の Enumerator の `%next_ok` は nil を返し、状態を変えない。 -/
theorem range_enum_nextOk {ms : Methods} {k a : Nat} {lo up : Int} {x : Bool} {fs : List (String × Value)} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x) :
    table ms (k + 1) "Enumerator#%next_ok" [.ref "Enumerator" a] c st = (.ok .nil, st) := by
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
  have i1 : isAV (Value.range lo up x) "Enumerator" = false := by rfl
  have i2 : isAV (Value.range lo up x) "Hash" = false := by rfl
  have i3 : isAV (Value.range lo up x) "Array" = false := by rfl
  have r4 : ("StringIO" ∈ reservedClassNames) = True := by simp; decide
  have i4 : isAV (Value.range lo up x) "StringIO" = false := by rfl
  have r5 : ("String" ∈ reservedClassNames) = True := by simp; decide
  have i5 : isAV (Value.range lo up x) "String" = false := by rfl
  have ho := (PlainRoot.base hf hrecv (by simp) (by simp)).ownRun
  simp [r1, r2, r3, r4, r5, i1, i2, i3, i4, i5, denoteArgs_cons, denoteArgs_nil, denote, dispatch_ownRun, selfVal, evalSelf,
    liftE, List.lookup, ho, Value.truthy, selfKey, rubym]

theorem range_nextOkNil {ms : Methods} {a : Nat} {lo up : Int} {x : Bool} {fs : List (String × Value)} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x) :
    NextOkNil ms h a := by
  refine ⟨PlainRoot.base hf hrecv (by simp) (by simp), ?_⟩
  intro k c st hh
  subst hh
  exact range_enum_nextOk hms hf hrecv

/-- Range の Enumerator の状態 `EnumObj` から、`next`・`peek` の一般の仕様の前提が出る。 -/
theorem range_enum_src {ms : Methods} {a : Nat} {lo up : Int} {x : Bool} {g : Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hO : EnumObj h a (.range lo up x) (.sym "each") g) (hfuel : rangeLen lo up x < c.fuel) :
    PackSeq ms c h a (rangeVals lo up x) ∧ NextOkNil ms h a := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := hO
  exact ⟨range_packSeq hms hf hrecv hmeth hfuel, range_nextOkNil hms hf hrecv⟩

theorem builtinEnumTarget_rangeEach :
    builtinEnumTarget? "Range#each" = some (enumrMakerM "Range" ("each", "each", false), false) := by
  kernel_rfl

/-- `(lo..up).each`（ブロックなし）は、ヒープの末尾に、Range の `each` を覚えた Enumerator を作る（位置 0）。 -/
theorem range_each_enumr {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Range#each") :
    ∃ fs, dispatch (table ms (k + 2)) (.range lo up x) "each" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      EnumSt (st.heap ++ [.fields fs]) st.heap.length (.range lo up x) (.sym "each") .nil 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hfb : enumFallback "Range" "each" false = true := by decide
  simp [dispatch, dispatchO, hfb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_rangeEach, invokeBuiltinO, invokeDefO, enumrMakerM,
    enumMethod, enumrNewE]
  simp [denote, rubym, selfVal, evalSelf, liftE, selfKey, denoteArgs_cons, denoteArgs_nil, newObj, ctorName,
    methodKey]
  have hpr : (Expr.new "Enumerator" [Expr.self, Expr.sym "each", Expr.nil]).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false, table_succ]
  simp [List.lookup, invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨[("@%arg", Value.nil), ("@%meth", Value.sym "each"), ("@%recv", Value.range lo up x)], by simp [fieldsGet],
    ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, Value.truthy]

end SpinelSem
