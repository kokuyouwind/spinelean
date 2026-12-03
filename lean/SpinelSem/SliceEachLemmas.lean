import SpinelSem.ChunkEachLemmas

/-!
# 段階61: ブロックを覚える `chunk_while`・`slice_when` の Enumerator の `each`

docs/decisions/2026-12-03-slice-each.md。`xs.chunk_while { |a, b| ... }`・`xs.slice_when { |a, b| ... }`（すぐに `.to_a` を
つけない形）を、`harness/ast.rb` は `xs.%chunk_while_e(proc { |a, b| ... })`・`xs.%slice_when_e(proc { ... })` にする（段階60）。
`%chunk_while_e` などは組の配列 `[xs, pr]` を作り、その `%chunk_while_y` などを覚えた Enumerator を返す。その Enumerator の
`each { |r| ... }` は、組の配列の `%chunk_while_y` を呼び、`%chunk_while_y` は `xs.%chunk_while_p(pr)` に `|x| yield x` の
ブロックを渡し、`%chunk_while_p` はとなりどうしの要素で Proc を呼びながら、区切りが決まるたびに区切りの配列を渡す。

- `sliceRuns cut ys`: となりどうし `a`・`b` で `cut a b` が真のところで切った区切りの列（`slice_when` のモデル。`chunk_while` は
  `cut` を Proc の値の否定にしたもの、`sliceCut`）。`sliceRuns_flatten` はつなぐと元に戻ること、`sliceRuns_ne_nil` は区切りが空でないこと
- `arr_slice_p_yields`: 中心の繰り返し（`%chunk_while_p`・`%slice_when_p`）。Proc の呼び出しは状態を変えずに true / false を返すこと
- `arr_slice_y_yields`・`enumr_slice_each_yields`: 組の配列の `%chunk_while_y` など、Enumerator の `each`（段階60 の `ChunkYields` の形）
- `arr_slice_enumr`: `xs.%chunk_while_e(pr)` などが組の配列と Enumerator をヒープの末尾に作る
-/

namespace SpinelSem

/-! ## 区切りのモデル -/

/-- `slice_when` の途中の状態: ためている区切り（最後の要素と区切りの要素）と、渡し終えた区切り。 -/
abbrev SliceSt := Option (Value × List Value) × List (List Value)

/-- 要素 `x` を1つ進める（`slicewhen_ii`）: ためている区切りがなければ `[x]` で始め、あれば最後の要素 `w` と `x` で `cut w x` が
真なら区切りを渡し終えて `[x]` で始め直し、偽なら区切りに `x` を足す。 -/
def sliceStep (cut : Value → Value → Bool) : SliceSt → Value → SliceSt
  | (none, acc), x => (some (x, [x]), acc)
  | (some (w, s), acc), x => if cut w x then (some (x, [x]), acc ++ [s]) else (some (x, s ++ [x]), acc)

def sliceAcc (cut : Value → Value → Bool) (xs : List Value) : SliceSt := xs.foldl (sliceStep cut) (none, [])

/-- **`slice_when` の区切り**（モデル）: となりどうし `a`・`b` で `cut a b` が真のところで切った区切りの列。 -/
def sliceRuns (cut : Value → Value → Bool) (xs : List Value) : List (List Value) :=
  (sliceAcc cut xs).2 ++ ((sliceAcc cut xs).1.map Prod.snd).toList

/-- `slice_when`（`inv = false`）と `chunk_while`（`inv = true`）で切るところ: Proc の値が `b` のとき、`slice_when` は `b`、
`chunk_while` は `!b` で切る。 -/
def sliceCut (inv : Bool) (g : Value → Value → Bool) (a x : Value) : Bool := if inv then !g a x else g a x

theorem sliceStep_acc (cut : Value → Value → Bool) (st : SliceSt) (x : Value) :
    ∃ more, (sliceStep cut st x).2 = st.2 ++ more := by
  obtain ⟨cur, acc⟩ := st
  cases cur with
  | none => exact ⟨[], by simp [sliceStep]⟩
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases h : cut w x
    · exact ⟨[s], by simp [sliceStep, h]⟩
    · exact ⟨[], by simp [sliceStep, h]⟩

theorem foldl_sliceStep_acc (cut : Value → Value → Bool) (l : List Value) (st : SliceSt) :
    ∃ more, (l.foldl (sliceStep cut) st).2 = st.2 ++ more := by
  induction l generalizing st with
  | nil => exact ⟨[], by simp⟩
  | cons x l ih =>
    obtain ⟨m1, h1⟩ := sliceStep_acc cut st x
    obtain ⟨m2, h2⟩ := ih (sliceStep cut st x)
    exact ⟨m1 ++ m2, by simp [List.foldl, h2, h1]⟩

/-- 先頭 `i` 個で渡し終えた区切りは、全体の区切りの先頭にある。 -/
theorem sliceAcc_take_prefix (cut : Value → Value → Bool) (xs : List Value) (i : Nat) :
    ∃ rest, sliceRuns cut xs = (sliceAcc cut (xs.take i)).2 ++ rest := by
  obtain ⟨m, hm⟩ := foldl_sliceStep_acc cut (xs.drop i) (sliceAcc cut (xs.take i))
  refine ⟨m ++ ((sliceAcc cut xs).1.map Prod.snd).toList, ?_⟩
  have : sliceAcc cut xs = (xs.drop i).foldl (sliceStep cut) (sliceAcc cut (xs.take i)) := by
    simp only [sliceAcc]; rw [← List.foldl_append, List.take_append_drop]
  simp [sliceRuns, this, hm]

theorem sliceAcc_take_succ (cut : Value → Value → Bool) (xs : List Value) (i : Nat) (hi : i < xs.length) :
    sliceAcc cut (xs.take (i + 1)) = sliceStep cut (sliceAcc cut (xs.take i)) xs[i] := by
  simp only [sliceAcc]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl

/-- 状態の中身をつないだもの（渡し終えた区切りと、ためている区切り）。 -/
def sliceFlat (st : SliceSt) : List Value := st.2.flatten ++ ((st.1.map Prod.snd).getD [])

theorem sliceStep_flat (cut : Value → Value → Bool) (st : SliceSt) (x : Value) :
    sliceFlat (sliceStep cut st x) = sliceFlat st ++ [x] := by
  obtain ⟨cur, acc⟩ := st
  cases cur with
  | none => simp [sliceStep, sliceFlat]
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases h : cut w x <;> simp [sliceStep, sliceFlat, h]

theorem foldl_sliceStep_flat (cut : Value → Value → Bool) (l : List Value) (st : SliceSt) :
    sliceFlat (l.foldl (sliceStep cut) st) = sliceFlat st ++ l := by
  induction l generalizing st with
  | nil => simp
  | cons x l ih => simp [List.foldl, ih, sliceStep_flat]

/-- **区切りをつなぐと元の列に戻る。** -/
theorem sliceRuns_flatten (cut : Value → Value → Bool) (xs : List Value) : (sliceRuns cut xs).flatten = xs := by
  have := foldl_sliceStep_flat cut xs (none, [])
  simp only [sliceFlat, List.flatten_nil, Option.map_none, Option.getD_none, List.append_nil, List.nil_append] at this
  have h2 : (sliceRuns cut xs).flatten = sliceFlat (sliceAcc cut xs) := by
    simp only [sliceRuns, sliceFlat]
    cases (sliceAcc cut xs).1 <;> simp
  rw [h2]; simpa [sliceFlat, sliceAcc] using this

/-- 区切りの長さの和は要素の数。 -/
theorem sliceRuns_sum_length (cut : Value → Value → Bool) (xs : List Value) :
    ((sliceRuns cut xs).map List.length).sum = xs.length := by
  rw [← List.length_flatten, sliceRuns_flatten]

/-- 状態の区切りはどれも空でない。 -/
def SliceNe (st : SliceSt) : Prop := (∀ r ∈ st.2, r ≠ []) ∧ ∀ w s, st.1 = some (w, s) → s ≠ []

theorem sliceStep_ne (cut : Value → Value → Bool) {st : SliceSt} (h : SliceNe st) (x : Value) :
    SliceNe (sliceStep cut st x) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨h1, h2⟩ := h
  cases cur with
  | none => exact ⟨h1, by intro w s hs; simp [sliceStep] at hs; rw [← hs.2]; simp⟩
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases hc : cut w x
    · refine ⟨?_, ?_⟩
      · intro r hr; simp [sliceStep, hc] at hr
        rcases hr with hr | rfl
        · exact h1 r hr
        · exact h2 w r rfl
      · intro w' s' hs; simp [sliceStep, hc] at hs; rw [← hs.2]; simp
    · refine ⟨?_, ?_⟩
      · intro r hr; simp [sliceStep, hc] at hr; exact h1 r hr
      · intro w' s' hs; simp [sliceStep, hc] at hs; rw [← hs.2]; simp

/-- **区切りはどれも空でない。** -/
theorem sliceRuns_ne_nil (cut : Value → Value → Bool) (xs : List Value) : ∀ r ∈ sliceRuns cut xs, r ≠ [] := by
  have key : ∀ (l : List Value) (st : SliceSt), SliceNe st → SliceNe (l.foldl (sliceStep cut) st) := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons x l ih => intro st h; exact ih _ (sliceStep_ne cut h x)
  obtain ⟨h1, h2⟩ := key xs (none, []) ⟨by simp, by simp⟩
  intro r hr
  simp only [sliceRuns, List.mem_append] at hr
  rcases hr with hr | hr
  · exact h1 r hr
  · simp only [sliceAcc] at h2 hr
    revert hr h2
    cases (xs.foldl (sliceStep cut) (none, [])).1 with
    | none => simp
    | some ws => obtain ⟨w, s⟩ := ws; intro h2 hr; simp at hr; rw [hr]; exact h2 w s rfl

/-- 区切りの数は要素の数以下。 -/
theorem sliceRuns_length_le (cut : Value → Value → Bool) (xs : List Value) : (sliceRuns cut xs).length ≤ xs.length := by
  have hne := sliceRuns_ne_nil cut xs
  have hs := sliceRuns_sum_length cut xs
  have : ∀ L : List (List Value), (∀ r ∈ L, r ≠ []) → L.length ≤ (L.map List.length).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons r L ih =>
      have hr : r ≠ [] := hL r (by simp)
      have : 1 ≤ r.length := List.length_pos_iff.2 hr
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := ih (fun r' h => hL r' (by simp [h])); omega
  have := this _ hne; omega

/-- `i` 番目に渡す値: ヒープ `H` の配列で、中身は `i` 番目の区切り。 -/
def sliceR (runs : List (List Value)) : Nat → Heap → Value → Prop := fun i H v =>
  ∃ hi : i < runs.length, ∃ q, v = .ref "Array" q ∧ arrGet H q = some runs[i]

/-- 段階65: `sliceR` に、渡す配列の番地が `lo` 以降（呼び出しの中で新しく作ったもの）であることを足したもの。
`to_a`・`select` が渡された配列そのものを結果の配列に入れるとき、結果の配列の書き換えで中身が変わらないことに使う。 -/
def sliceRF (lo : Nat) (runs : List (List Value)) : Nat → Heap → Value → Prop := fun i H v =>
  ∃ hi : i < runs.length, ∃ q, v = .ref "Array" q ∧ lo ≤ q ∧ arrGet H q = some runs[i]

theorem sliceRF_sliceR {lo : Nat} {runs : List (List Value)} {i : Nat} {H : Heap} {v : Value}
    (h : sliceRF lo runs i H v) : sliceR runs i H v := by
  obtain ⟨hi, q, h1, -, h2⟩ := h
  exact ⟨hi, q, h1, h2⟩

end SpinelSem

namespace SpinelSem
set_option linter.unusedSimpArgs false

/-! ## 中心の繰り返し（`%chunk_while_p`・`%slice_when_p`） -/

/-- Proc を受けて区切りを yield する本体の名前（`inv = true` が `chunk_while`）。 -/
def slicePName (inv : Bool) : String := if inv then chunkWhilePName else sliceWhenPName
/-- 組の配列のメソッドの名前（Enumerator が覚えるメソッド）。 -/
def sliceYName (inv : Bool) : String := if inv then chunkWhileYName else sliceWhenYName
/-- Enumerator を作るメソッドの名前。 -/
def sliceEName (inv : Bool) : String := if inv then chunkWhileEName else sliceWhenEName

theorem builtinEnumTarget_arrSliceP (inv : Bool) :
    builtinEnumTarget? (blockName (methodKey "Array" (slicePName inv))) =
      some (enumMethod "Array" (slicePName inv) [cmpA] [] (enumSliceWhenPE inv), true) := by
  cases inv <;> with_unfolding_all rfl

theorem slicePName_ne (inv : Bool) : (blockName (methodKey "Array" (slicePName inv)) = procCallName) = False :=
  eq_false (by cases inv <;> decide)

/-- `slicewhen_i` の本体の、ためている区切りの状態（変数 `%s`・`%w` と、ヒープの `L` 番地以降に置いた配列）。 -/
def SliceCur (ys : List Value) : Option (Value × List Value) → Nat → St → Prop
  | none, _, s => List.lookup enumS s.env = some .nil
  | some (w, run), L, s => w ∈ ys ∧ List.lookup enumW s.env = some w ∧
      ∃ q, List.lookup enumS s.env = some (.ref "Array" q) ∧ L ≤ q ∧ arrGet s.heap q = some run

/-- 切るかどうかの条件（`chunk_while` は Proc の値の否定）の評価。 -/
theorem slice_cond_run (inv : Bool) (call : Callee) (c : Ctx) (s : St) {gv : Bool}
    (hy : List.lookup enumY s.env = some (.bool gv)) :
    denote call (if inv then Expr.notOp (.var enumY) else .var enumY) c s =
      (.ok (.bool (if inv then !gv else gv)), s) := by
  have hy' : s.env.lookup enumY = .bool gv := Env.lookup_of_lookup hy
  cases inv <;> cases gv <;> simp [denote, rubym, var_run, hy', notM, Value.truthy, RubyM.bind_run]

/-- 切るかどうかの条件の評価（段階67、Proc の値 `v` は何でもよい）: `chunk_while` は `!v`（真偽値）、`slice_when` は `v` そのもの。 -/
theorem slice_cond_run_v (inv : Bool) (call : Callee) (c : Ctx) (s : St) {v : Value}
    (hy : List.lookup enumY s.env = some v) :
    denote call (if inv then Expr.notOp (.var enumY) else .var enumY) c s =
      (.ok (if inv then .bool (!v.truthy) else v), s) := by
  have hy' : s.env.lookup enumY = v := Env.lookup_of_lookup hy
  cases inv <;> simp [denote, rubym, var_run, hy', notM, RubyM.bind_run]

theorem lookup_restore_xyc' {E0 : Env} (hx : List.lookup "%x" E0 = none) (hy : List.lookup "%y" E0 = none)
    (hc : List.lookup "%c" E0 = none) (E : Env) (z : String) :
    List.lookup z (restoreVars E0 ["%x", "%y", "%c"] E) = if z = "%x" ∨ z = "%y" ∨ z = "%c" then none else List.lookup z E :=
  lookup_restore_xyc hx hy hc E z

/-- `arr_slice_p_yieldsF` の、Proc が真偽値以外も返してよい形（段階67）: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。 -/
theorem arr_slice_p_yieldsF_v (inv : Bool) {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {g : Value → Value → Bool}
    (hms : NoDef ms (blockName (methodKey "Array" (slicePName inv)))) (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    ChunkYieldsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" (slicePName inv))) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceRF h.length (sliceRuns (sliceCut inv g) ys)) := by
  intro y st J _ hst hJe hJh hJ0 hy
  obtain ⟨h1, h2, h3⟩ := hms
  have hcp : (if inv = true then (Expr.var enumY).notOp else Expr.var enumY).hasProcRet = false := by cases inv <;> rfl
  dsimp only
  rw [table_succ]
  simp only [Methods.find?] at h1
  simp [invokeO, h1, h2, h3, slicePName_ne, builtinEnumTarget_arrSliceP, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumSliceWhenPE, enumSeqs, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumProcCallE, enumPushE, hcp]
  have hCrun := slice_cond_run_v inv
  generalize hC : (if inv = true then (Expr.var enumY).notOp else Expr.var enumY) = C at hCrun
  generalize hB : Expr.seq _ _ = B
  let runs := sliceRuns (sliceCut inv g) ys
  have key : ∃ S, denote (table ms (k+1)) B { c with blk := some y }
      { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b), (cmpA, Value.ref "Proc" p)],
        out := st.out, heap := st.heap, frames := st.frames } = (.ok .nil, S) ∧
      HeapUpd W h S.heap ∧ J runs.length S := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumS, enumW,
      denoteArgs_nil, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let cut := sliceCut inv g
    let I : Nat → St → Prop := fun i s => arrGet s.heap b = some ys ∧
      List.lookup selfKey s.env = some (.ref "Array" b) ∧ List.lookup cmpA s.env = some (.ref "Proc" p) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup enumX s.env = none ∧ List.lookup enumY s.env = none ∧ List.lookup cmpVar s.env = none ∧
      ∃ H0 t, s.heap = H0 ++ t ∧ HeapUpd W h H0 ∧ J (sliceAcc cut (ys.take i)).2.length { s with heap := H0 } ∧
        SliceCur ys (sliceAcc cut (ys.take i)).1 H0.length s
    have hstep : ∀ i (hi : i < ys.length) s, I i s →
        (∃ v s', BK.run [ys[i]] { c with blk := some y } s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [ys[i]] { c with blk := some y } s = (.error e, s') ∧ False) := by
      intro i hi s ⟨hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩
      left
      subst hBK
      have hxi : ys[i] ∈ ys := List.getElem_mem hi
      have hext : HeapUpd W h s.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
      simp only [enumX, enumY, cmpVar] at hx hyv hcv
      have hsucc := sliceAcc_take_succ cut ys i hi
      generalize hcs : sliceAcc cut (ys.take i) = cs at hJs hcur hsucc
      obtain ⟨cur, acc⟩ := cs
      cases cur with
      | none =>
        have hs0 : s.env.lookup "%s" = .nil := Env.lookup_of_lookup hcur
        simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
          Env.lookup_set_self, var, Env.lookup_set_of_ne, hs0, arrLit, allocO, isAVH_nil_nil]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
        simp only [sliceStep] at hsucc
        have hL : H0.length ≤ s.heap.length := by rw [hH]; simp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, H0, t ++ [.arr [ys[i]]], by simp [hH], hH0, ?_, ?_⟩
        · exact arrGet_append_list hb _
        all_goals try simp only [lookup_restore_xyc hx hyv hcv]
        · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
        · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
        · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
        · simp [enumX]
        · simp [enumY]
        · simp [cmpVar]
        · rw [hsucc]; exact hJe _ _ _ hJs
        · rw [hsucc]
          simp only [SliceCur, lookup_restore_xyc hx hyv hcv]
          refine ⟨hxi, by simp [lookup_set_ne, lookup_set_self, enumW], s.heap.length, by simp [lookup_set_ne, lookup_set_self, enumS], hL, ?_⟩
          simp [arrGet]
      | some wr =>
        obtain ⟨wk, run⟩ := wr
        obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
        have hs0 : s.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
        have hw0 : s.env.lookup "%w" = wk := Env.lookup_of_lookup hw
        have hbl : b < h.length := arrGet_lt ha
        have hH0l : h.length ≤ H0.length := hH0.1
        have hbq : b ≠ q := by omega
        have hql : q < s.heap.length := arrGet_lt hqa
        obtain ⟨v, hv, hvt⟩ := hcall _ hwk _ hxi k { mode := c.mode, fuel := c.fuel, blk := some y }
          { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames } rfl hext
        have hdisp : dispatch (table ms (k + 1)) (s.env.lookup "%a") "call" [wk, ys[i]] { mode := c.mode, fuel := c.fuel, blk := some y }
            { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames } =
            (.ok v, { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames }) := by
          simp only [cmpA] at ha'
          rw [Env.lookup_of_lookup ha', dispatch_proc]
          exact hv
        have hC2 := hCrun (table ms (k + 1)) { mode := c.mode, fuel := c.fuel, blk := some y }
          { env := (s.env.set "%x" ys[i]).set "%y" v, out := s.out, heap := s.heap, frames := s.frames }
          (v := v) (by simp [lookup_set_self, enumY])
        have hvt' : (if inv then Value.bool (!v.truthy) else v).truthy = cut wk ys[i] := by
          show _ = sliceCut inv g wk ys[i]
          rw [sliceCut, ← hvt]
          cases inv
          · rfl
          · generalize v.truthy = tv; cases tv <;> rfl
        generalize (if inv then Value.bool (!v.truthy) else v) = r at hC2 hvt'
        simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
          Env.lookup_set_self, var, Env.lookup_set_of_ne, hs0, hw0, isAVH_arr_nil, hdisp, hC2]
        simp only [sliceStep] at hsucc
        by_cases hk : cut wk ys[i] = true
        · simp only [hvt', hk, ↓reduceIte]
          simp only [hk, ite_true] at hsucc
          have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" v) = some (.bool true) := by
            simpa [lookup_set_ne, blockMarker] using hm
          obtain ⟨rest, hrest⟩ := sliceAcc_take_prefix cut ys (i + 1)
          rw [hsucc] at hrest
          have hlt : acc.length < runs.length := by simp only [runs]; rw [hrest]; simp
          have hget : runs[acc.length] = run := by
            have : ∀ (L : List (List Value)) (hL : L = acc ++ [run] ++ rest) (h' : acc.length < L.length),
                L[acc.length] = run := by intro L hL h'; subst hL; simp
            exact this runs hrest hlt
          have hJ2 : J acc.length (St.mk ((s.env.set "%x" ys[i]).set "%y" v) s.out s.heap s.frames) := by
            have := hJh _ _ t hJs
            have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" v) this
            simpa [hH] using this
          have hR : sliceRF h.length runs acc.length s.heap (.ref "Array" q) := ⟨hlt, q, rfl, by omega, by rw [hget]; exact hqa⟩
          obtain ⟨v3, s3, hy3, he3, hu3, hJ3⟩ := hy acc.length hlt _ _ hJ2 hext hR
          simp only [yieldM, yieldO, hm2, hy3]
          simp [bindO, he3, Env.lookup_set_of_ne, Env.lookup_set_self, arrLit, allocO]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, s3.heap, [.arr [ys[i]]], rfl,
            hext.trans hu3, ?_, ?_⟩
          · simp only; exact arrGet_append_list (hu3.arrGet hbW hb) _
          all_goals try simp only [lookup_restore_xyc hx hyv hcv, he3]
          · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
          · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp [enumX]
          · simp [enumY]
          · simp [cmpVar]
          · rw [hsucc]; simpa using hJe _ _ _ hJ3
          · rw [hsucc]
            simp only [SliceCur, lookup_restore_xyc hx hyv hcv, he3]
            refine ⟨hxi, by simp [lookup_set_ne, lookup_set_self, enumW], s3.heap.length,
              by simp [lookup_set_ne, lookup_set_self, enumS], Nat.le_refl _, ?_⟩
            simp [arrGet]
        · simp only [hvt', hk, ↓reduceIte]
          simp only [hk] at hsucc
          have hpush : ∀ E : Env, arraySendO c.mode q "<<" [ys[i]] { env := E, out := s.out, heap := s.heap, frames := s.frames } =
              (.ok (.ref "Array" q), { env := E, out := s.out, heap := s.heap.set q (.arr (run ++ [ys[i]])), frames := s.frames }) := by
            intro E; simp [arraySendO, hqa, St.setHeap]
          simp [Env.lookup_set_of_ne, Env.lookup_set_self, dispatch_array, hpush]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          obtain ⟨t', ht'⟩ := set_append_ext (t := t) hq (.arr (run ++ [ys[i]]))
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, H0, t', by rw [hH, ht'], hH0, ?_, ?_⟩
          · simp only; rw [arrGet_set_ne hbq.symm]; exact hb
          all_goals try simp only [lookup_restore_xyc hx hyv hcv]
          · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
          · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp [enumX]
          · simp [enumY]
          · simp [cmpVar]
          · rw [hsucc]; exact hJe _ _ _ hJs
          · rw [hsucc]
            simp only [SliceCur, lookup_restore_xyc hx hyv hcv]
            refine ⟨hxi, by simp [lookup_restore_xyc hx hyv hcv, lookup_set_ne, lookup_set_self, enumW], q,
              by simpa [lookup_restore_xyc hx hyv hcv, lookup_set_ne, enumS] using hsq, hq, ?_⟩
            exact arrGet_set_self hql _
    have h0 : I 0 { env := [("%s", Value.nil), ("%block", Value.bool true), ("self", Value.ref "Array" b),
        ("%a", Value.ref "Proc" p)], out := st.out, heap := st.heap, frames := st.frames } := by
      refine ⟨hst.arrGet hbW ha, rfl, rfl, rfl, rfl, rfl, rfl, st.heap, [], by simp,
        hst, ?_, rfl⟩
      simpa [sliceAcc] using hJe _ _ _ hJ0
    obtain ⟨s', hloop, hI⟩ := (each_arr_stops (mode := c.mode) I (fun _ _ => False) (fun i s hI => hI.1) hstep hfuel h0).resolve_right
      (fun ⟨_, _, _, hF⟩ => hF)
    simp only [Block.run] at hloop ⊢
    rw [hloop]
    simp only [bindO]
    obtain ⟨hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩ := hI
    rw [List.take_of_length_le (Nat.le_refl _)] at hJs hcur
    generalize hcs : sliceAcc cut ys = cs at hJs hcur
    have hruns : runs = cs.2 ++ (cs.1.map Prod.snd).toList := by simp [runs, sliceRuns, ← hcs, cut]
    obtain ⟨cur, acc⟩ := cs
    have hext : HeapUpd W h s'.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
    cases cur with
    | none =>
      have hs0 : List.lookup "%s" s'.env = some .nil := hcur
      simp [hs0, isAVH_nil_nil, bindO]
      refine ⟨hext, ?_⟩
      have := hJh _ _ t hJs
      show J runs.length s'
      rw [hruns]
      simpa [← hH] using this
    | some wr =>
      obtain ⟨wk, run⟩ := wr
      obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
      simp only [enumS, enumW] at hsq hw
      simp [hsq, isAVH_arr_nil, bindO, denoteArgs_cons, denoteArgs_nil, denote, rubym, var]
      have hruns' : runs = acc ++ [run] := by simpa using hruns
      have hlt : acc.length < runs.length := by rw [hruns']; simp
      have hget : runs[acc.length] = run := by
        have : ∀ (L : List (List Value)) (hL : L = acc ++ [run]) (h' : acc.length < L.length),
            L[acc.length] = run := by intro L hL h'; subst hL; simp
        exact this runs hruns' hlt
      have hJ2 : J acc.length s' := by
        have := hJh _ _ t hJs
        rw [← hH] at this; exact this
      have hR : sliceRF h.length runs acc.length s'.heap (.ref "Array" q) :=
        ⟨hlt, q, rfl, by have := hH0.1; omega, by rw [hget]; exact hqa⟩
      obtain ⟨v3, s3, hy3, he3, hu3, hJ3⟩ := hy acc.length hlt _ _ hJ2 hext hR
      have hs0 : s'.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
      rw [hs0]
      simp only [Functor.map, RubyM.bind, yieldM, yieldO, hm, hy3, bindO, Function.comp, RubyM.pure]
      refine ⟨_, rfl, hext.trans hu3, ?_⟩
      show J runs.length s3
      rw [hruns']; simpa using hJ3
  obtain ⟨S, hS, hSh, hSJ⟩ := key
  rw [hS]
  exact ⟨_, _, rfl, rfl, hSh, by simpa using hJe _ _ st.env hSJ⟩

/-- **`%chunk_while_p(pr)`・`%slice_when_p(pr)` は区切りを順に渡す**（段階65 の形。書き換えてよい番地 `W` つき）: 番地 `b` の
配列 `ys` について、Proc `pr` の呼び出しが状態を変えずに `ys` の要素どうしで true / false（`g a x`）を返すなら、`sliceCut inv g` で
切った区切りの配列を順にブロックに渡す。渡す配列は呼び出しの中で作った新しいもの（番地は `h.length` 以降、`sliceRF`）。 段階67 で `arr_slice_p_yieldsF_v` の系にした（主張は変えていない）。 -/
theorem arr_slice_p_yieldsF (inv : Bool) {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {g : Value → Value → Bool}
    (hms : NoDef ms (blockName (methodKey "Array" (slicePName inv)))) (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s)) :
    ChunkYieldsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" (slicePName inv))) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceRF h.length (sliceRuns (sliceCut inv g) ys)) :=
  arr_slice_p_yieldsF_v (inv := inv) (W := W) (ms := ms) (k := k) (b := b) (p := p) (c := c) (h := h) (ys := ys) (g := g) (hms := hms) (hbW := hbW) (ha := ha) (hfuel := hfuel) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-- `arr_slice_p_yields` の、Proc が真偽値以外も返してよい形（段階67）: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。 -/
theorem arr_slice_p_yields_v (inv : Bool) {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {g : Value → Value → Bool}
    (hms : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    ChunkYields (fun y s => table ms (k + 2) (blockName (methodKey "Array" (slicePName inv))) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceR (sliceRuns (sliceCut inv g) ys)) :=
  chunkYields_of_W (ChunkYieldsW.mono_R (fun _ _ _ h => sliceRF_sliceR h)
    (arr_slice_p_yieldsF_v inv (W := fun _ => False) hms id ha hfuel
      (fun a ha x hx k' c' s hm hs => hcall a ha x hx k' c' s hm (heapUpd_false_iff.1 hs))))

/-- 段階61 の形（ブロックはヒープを末尾に伸ばすだけ、`sliceR`）。段階65 で `arr_slice_p_yieldsF` の系にした（主張は変えていない）。 段階67 で `arr_slice_p_yields_v` の系にした（主張は変えていない）。 -/
theorem arr_slice_p_yields (inv : Bool) {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {g : Value → Value → Bool}
    (hms : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s)) :
    ChunkYields (fun y s => table ms (k + 2) (blockName (methodKey "Array" (slicePName inv))) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceR (sliceRuns (sliceCut inv g) ys)) :=
  arr_slice_p_yields_v (inv := inv) (ms := ms) (k := k) (b := b) (p := p) (c := c) (h := h) (ys := ys) (g := g) (hms := hms) (ha := ha) (hfuel := hfuel) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-! ## 組の配列の `%chunk_while_y`・`%slice_when_y`、Enumerator の `each`、Enumerator を作る `%chunk_while_e`・`%slice_when_e` -/

theorem builtinEnumTarget_arrSliceY (inv : Bool) :
    builtinEnumTarget? (blockName (methodKey "Array" (sliceYName inv))) =
      some (enumMethod "Array" (sliceYName inv) [] [] (enumChunkFwdE (slicePName inv)), true) := by
  cases inv <;> with_unfolding_all rfl

theorem sliceYName_ne (inv : Bool) : (blockName (methodKey "Array" (sliceYName inv)) = procCallName) = False :=
  eq_false (by cases inv <;> decide)

/-- `arr_slice_y_yields` の、Proc が真偽値以外も返してよい形（段階67）: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。 -/
theorem arr_slice_y_yields_v (inv : Bool) {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {g : Value → Value → Bool}
    (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    ChunkYields (fun y s => table ms (k + 3) (blockName (methodKey "Array" (sliceYName inv))) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceR (sliceRuns (sliceCut inv g) ys)) := by
  intro Y st J _ hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms1
  dsimp only
  rw [table_succ]
  simp only [Methods.find?] at h1
  simp [invokeO, h1, h2, h3, sliceYName_ne, builtinEnumTarget_arrSliceY, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, withHomeO, catchRetO, enumChunkFwdE, Expr.hasProcRet, Expr.hasProcRetList]
  obtain ⟨t0, ht0⟩ := hst
  have hw' : arrGet st.heap w = some [.ref "Array" b, .ref "Proc" p] := by rw [ht0]; exact arrGet_append_list hw _
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, Env.lookup, selfKey, denoteArgs_cons, denoteArgs_nil,
    dispatch_array, arraySendO, hw', arrIndex, blockMarker, normIndex]
  have hf : enumFallback "Array" (slicePName inv) true = true := by cases inv <;> decide
  rw [sendBlock_array_enum _ _ hf]
  have hin := arr_slice_p_yields_v inv (k := k) hms2 ha hfuel hcall
  have hfw := chunkYields_fwd (ls := [enumX]) (fun E v hx _ => restore_x_set hx v) hin (table ms (k + 2))
    { c with blk := some Y }
  obtain ⟨r, s', hr, he', hh', hJn⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Array" w)] st.out
    st.heap st.frames) J ⟨rfl, rfl, by simp [enumX]⟩ ⟨t0, ht0⟩ hJe hJh (by simpa using hJe _ _ _ hJ0) hY
  dsimp only [blockM] at hr ⊢
  simp only [denote] at hr
  rw [hr]
  exact ⟨r, _, rfl, rfl, hh', by simpa using hJe _ _ st.env hJn⟩

/-- 組の配列 `[xs, pr]` の `%chunk_while_y`・`%slice_when_y`（`Enumerator#each` が呼ぶ）も、`xs` の区切りを順にブロックに渡す。 段階67 で `arr_slice_y_yields_v` の系にした（主張は変えていない）。 -/
theorem arr_slice_y_yields (inv : Bool) {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {g : Value → Value → Bool}
    (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s)) :
    ChunkYields (fun y s => table ms (k + 3) (blockName (methodKey "Array" (sliceYName inv))) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceR (sliceRuns (sliceCut inv g) ys)) :=
  arr_slice_y_yields_v (inv := inv) (ms := ms) (k := k) (w := w) (b := b) (p := p) (c := c) (h := h) (ys := ys) (g := g) (hms1 := hms1) (hms2 := hms2) (hw := hw) (ha := ha) (hfuel := hfuel) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-- `enumr_slice_each_yields` の、Proc が真偽値以外も返してよい形（段階67）: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。 -/
theorem enumr_slice_each_yields_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    ChunkYields (fun y s => table ms (k + 4) (blockName "Enumerator#each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceR (sliceRuns (sliceCut inv g) ys)) := by
  intro Y st J _ hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms0
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEach]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE false) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  obtain ⟨t0, ht0⟩ := hst
  have hf' : fieldsGet st.heap a = some fs := by rw [ht0]; exact fieldsGet_append_list hf _
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  have hin := arr_slice_y_yields_v inv (k := k) (c := c) hms1 hms2 hw ha hfuel hcall
  have hfw := chunkYields_fwd (ls := [enumX, enumY]) (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    hin (table ms (k + 3)) { c with blk := some Y }
  obtain ⟨r, s', hr, he', hh', hJn⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Enumerator" a)] st.out
    st.heap st.frames) J ⟨rfl, rfl, by simp [enumX, enumY]⟩ ⟨t0, ht0⟩ hJe hJh (by simpa using hJe _ _ _ hJ0) hY
  dsimp only [blockM] at hr
  simp only [denote] at hr
  cases inv
  · have hcs : caseSelect c.mode (Value.sym (sliceYName false)) (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 21 := by
      cases c.mode <;> rfl
    simp only [caseM, hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE false)) _ 21 (by decide)]
    simp [enumrKinds, enumrCallE, enumrValueKinds, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv,
      denoteArgs_nil, List.lookup]
    rw [sendBlock_array_enum _ _ (by decide)]
    dsimp only [blockM]
    simp only [sliceYName, sliceWhenYName, chunkWhileYName, Bool.false_eq_true, ↓reduceIte] at hr
    rw [hr]
    exact ⟨r, _, rfl, rfl, hh', by simpa using hJe _ _ st.env hJn⟩
  · have hcs : caseSelect c.mode (Value.sym (sliceYName true)) (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 20 := by
      cases c.mode <;> rfl
    simp only [caseM, hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE false)) _ 20 (by decide)]
    simp [enumrKinds, enumrCallE, enumrValueKinds, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv,
      denoteArgs_nil, List.lookup]
    rw [sendBlock_array_enum _ _ (by decide)]
    dsimp only [blockM]
    simp only [sliceYName, sliceWhenYName, chunkWhileYName, Bool.false_eq_true, ↓reduceIte] at hr
    rw [hr]
    exact ⟨r, _, rfl, rfl, hh', by simpa using hJe _ _ st.env hJn⟩

/-- **`chunk_while`・`slice_when` の Enumerator の `each`**: 番地 `a` の Enumerator が組の配列 `[xs, pr]`（番地 `w`）の
`%chunk_while_y`（`inv = true`）・`%slice_when_y`（`inv = false`）を覚えていれば、`xs` の区切りの配列を順にブロックに渡す。 段階67 で `enumr_slice_each_yields_v` の系にした（主張は変えていない）。 -/
theorem enumr_slice_each_yields (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s)) :
    ChunkYields (fun y s => table ms (k + 4) (blockName "Enumerator#each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceR (sliceRuns (sliceCut inv g) ys)) :=
  enumr_slice_each_yields_v (inv := inv) (ms := ms) (k := k) (a := a) (w := w) (b := b) (p := p) (fs := fs) (c := c) (h := h) (ys := ys) (g := g) (hms0 := hms0) (hms1 := hms1) (hms2 := hms2) (hf := hf) (hrecv := hrecv) (hmeth := hmeth) (hw := hw) (ha := ha) (hfuel := hfuel) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

theorem builtinEnumTarget_arrSliceE (inv : Bool) :
    builtinEnumTarget? (methodKey "Array" (sliceEName inv)) =
      some (enumMethod "Array" (sliceEName inv) [cmpA] [] (enumChunkEnumrE (sliceYName inv)), false) := by
  cases inv <;> with_unfolding_all rfl

/-- **`xs.chunk_while { ... }`・`xs.slice_when { ... }`**（`%chunk_while_e(pr)`・`%slice_when_e(pr)`）は、ヒープの末尾に
組の配列 `[xs, pr]` と、その `%chunk_while_y`・`%slice_when_y` を覚えた Enumerator を作る。 -/
theorem arr_slice_enumr (inv : Bool) {ms : Methods} {k b p : Nat} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms (methodKey "Array" (sliceEName inv))) :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) (sliceEName inv) [.ref "Proc" p] c st =
      (.ok (.ref "Enumerator" (st.heap.length + 1)),
        { st with heap := st.heap ++ [.arr [.ref "Array" b, .ref "Proc" p], .fields fs] }) ∧
      fieldsGet (st.heap ++ [.arr [.ref "Array" b, .ref "Proc" p], .fields fs]) (st.heap.length + 1) = some fs ∧
      Env.lookup fs enumrRecv = .ref "Array" st.heap.length ∧ Env.lookup fs enumrMeth = .sym (sliceYName inv) := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have ht := builtinEnumTarget_arrSliceE inv
  cases inv
  all_goals
    simp only [sliceEName, sliceYName, chunkWhileEName, sliceWhenEName, chunkWhileYName, sliceWhenYName,
      Bool.false_eq_true, ↓reduceIte] at ht h1 h2 h3 ⊢
    simp [dispatch, dispatchO]
    rw [table_succ]
    simp only [methodKey, String.reduceAppend] at ht h1 h2 h3
    simp [invokeO, methodKey, h1, h2, h3, procCallName, ht, invokeBuiltinO, invokeDefO, enumMethod, enumChunkEnumrE]
    simp only [Expr.hasProcRet, Expr.hasProcRetList, Bool.or_false, Bool.false_or, withHomeO_false]
    simp [denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons,
      denoteArgs_nil, newObj, ctorName, methodKey, symLit, var, Env.lookup, cmpA, arrLit, allocO, bindO]
    simp only [table_succ]
    simp [List.lookup, invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
    have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                      ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                        ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                          ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
    simp only [hpr2, withHomeO_false]
    simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
      enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
