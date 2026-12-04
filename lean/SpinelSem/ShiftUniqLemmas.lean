import SpinelSem.ArrayIndexLemmas

/-!
# 段階78: ブロックつきの Array#uniq・Array#delete の一般の仕様と Array#shift

docs/decisions/2026-12-03-shift-uniq-block.md。

- `uniqByL`: 前から見て、ブロックの値（キー）がはじめて出た要素だけを残した列（`Array#uniq { ... }` の結果）
- `arr_uniq_blk_call`: ブロックつきの `uniq`。ブロックが状態を変えずに要素 `x` について Hash のキーにできる値 `q x` を返すなら、
  結果は `uniqByL q xs` の新しい配列。キーの列 `(uniqByL q xs).map q` には同じものが2度出ず（`uniqByL_keys_nodup`）、
  元のどの要素のキーも結果のどれかのキーと同じ（`uniqByL_covers`）
- `arr_delete_blk_int_call`: Integer の配列のブロックつきの `delete(n)`。`n` があればブロックを呼ばずに取り除き、
  なければ状態を変えずにブロックの値を返す
- `arr_shift_run`・`arr_shift_n_run`: `shift`・`shift(n)`
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-! ## キーではじめて出た要素だけを残す列 -/

/-- 末尾に1つずつ足していく形の帰納法。 -/
theorem listSnocInd {α : Type} {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ l x, motive l → motive (l ++ [x])) (l : List α) : motive l := by
  have : ∀ r : List α, motive r.reverse := by
    intro r
    induction r with
    | nil => exact nil
    | cons x r ih => simpa using snoc _ x ih
  simpa using this l.reverse

/-- `uniqByL` の1歩: キーの列と結果の列の組に要素 `x` を足す。 -/
def uniqByStep {α β : Type} [DecidableEq β] (f : α → β) (acc : List β × List α) (x : α) : List β × List α :=
  if f x ∈ acc.1 then acc else (acc.1 ++ [f x], acc.2 ++ [x])

/-- `uniqByL` の途中の組（これまでに出たキーの列と、結果の列）。 -/
def uniqByAcc {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) : List β × List α :=
  xs.foldl (uniqByStep f) ([], [])

/-- 前から見て、キー `f x` がはじめて出た要素だけを残した列（`Array#uniq { |x| f(x) }` の結果）。 -/
def uniqByL {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) : List α := (uniqByAcc f xs).2

theorem uniqByAcc_snoc {α β : Type} [DecidableEq β] (f : α → β) (l : List α) (x : α) :
    uniqByAcc f (l ++ [x]) = uniqByStep f (uniqByAcc f l) x := by
  simp [uniqByAcc, List.foldl_append]

/-- 途中の組のキーの列は、結果の列のキーを並べたもの。 -/
theorem uniqByAcc_fst {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) :
    (uniqByAcc f xs).1 = (uniqByL f xs).map f := by
  induction xs using listSnocInd with
  | nil => rfl
  | snoc l x ih =>
    simp only [uniqByL] at ih ⊢
    rw [uniqByAcc_snoc]
    unfold uniqByStep
    split <;> simp [ih]

theorem uniqByL_snoc {α β : Type} [DecidableEq β] (f : α → β) (l : List α) (x : α) :
    uniqByL f (l ++ [x]) = if f x ∈ (uniqByL f l).map f then uniqByL f l else uniqByL f l ++ [x] := by
  have h := uniqByAcc_fst f l
  simp only [uniqByL] at h ⊢
  rw [uniqByAcc_snoc]
  unfold uniqByStep
  simp only [h]
  split <;> simp_all

/-- 結果の列のキーには同じものが2度出ない。 -/
theorem uniqByL_keys_nodup {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) : ((uniqByL f xs).map f).Nodup := by
  induction xs using listSnocInd with
  | nil => simp [uniqByL, uniqByAcc]
  | snoc l x ih =>
    rw [uniqByL_snoc]
    split
    · exact ih
    · next h => rw [List.map_append, List.nodup_append]; simp_all

/-- 結果の列は元の列の部分列（順を保って要素を選んだもの）。 -/
theorem uniqByL_sublist {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) : (uniqByL f xs).Sublist xs := by
  induction xs using listSnocInd with
  | nil => simp [uniqByL, uniqByAcc]
  | snoc l x ih =>
    rw [uniqByL_snoc]
    split
    · exact ih.trans (List.sublist_append_left _ _)
    · exact ih.append (List.Sublist.refl _)

/-- 元の列のどの要素についても、結果の列に同じキーの要素がある。 -/
theorem uniqByL_covers {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) : ∀ x ∈ xs, ∃ y ∈ uniqByL f xs, f y = f x := by
  induction xs using listSnocInd with
  | nil => simp
  | snoc l x ih =>
    intro z hz
    rw [uniqByL_snoc]
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨y, hy, hfy⟩ := ih z hz
      split
      · exact ⟨y, hy, hfy⟩
      · exact ⟨y, List.mem_append_left _ hy, hfy⟩
    · simp at hz; subst hz
      split
      · next h => obtain ⟨y, hy, hfy⟩ := List.mem_map.1 h; exact ⟨y, hy, hfy⟩
      · exact ⟨z, by simp, rfl⟩

theorem uniqByL_short {α β : Type} [DecidableEq β] (f : α → β) {xs : List α} (h : xs.length ≤ 1) : uniqByL f xs = xs := by
  match xs, h with
  | [], _ => rfl
  | [x], _ => simp [uniqByL, uniqByAcc, uniqByStep]

/-- キーを要素そのものにすると、ブロックなしの `uniqL` と同じ。 -/
theorem uniqByL_id {α : Type} [DecidableEq α] (xs : List α) : uniqByL id xs = uniqL xs := by
  induction xs using listSnocInd with
  | nil => rfl
  | snoc l x ih =>
    rw [uniqByL_snoc, uniqL_snoc, ih]; simp

/-- 要素を `g` で写してから `q` をキーにするのは、キー `q ∘ g` で選んでから写すのと同じ。 -/
theorem uniqByL_map {α γ β : Type} [DecidableEq β] (q : γ → β) (g : α → γ) (xs : List α) :
    uniqByL q (xs.map g) = (uniqByL (q ∘ g) xs).map g := by
  induction xs using listSnocInd with
  | nil => rfl
  | snoc l x ih =>
    rw [List.map_append, List.map_singleton, uniqByL_snoc, uniqByL_snoc, ih, List.map_map]
    by_cases hm : (q ∘ g) x ∈ (uniqByL (q ∘ g) l).map (q ∘ g)
    · have hm' : q (g x) ∈ List.map (q ∘ g) (uniqByL (q ∘ g) l) := hm
      simp only [hm, hm', ite_true]
    · have hm' : q (g x) ∉ List.map (q ∘ g) (uniqByL (q ∘ g) l) := hm
      simp only [hm, hm', ite_false, List.map_append, List.map_singleton]

/-- キーを1対1の関数 `h` で写しても、選ばれる要素は同じ。 -/
theorem uniqByL_comp_inj {α β δ : Type} [DecidableEq β] [DecidableEq δ] (h : β → δ) (hh : ∀ a b, h a = h b → a = b)
    (f : α → β) (xs : List α) : uniqByL (h ∘ f) xs = uniqByL f xs := by
  induction xs using listSnocInd with
  | nil => rfl
  | snoc l x ih =>
    rw [uniqByL_snoc, uniqByL_snoc, ih]
    have : (h ∘ f) x ∈ (uniqByL f l).map (h ∘ f) ↔ f x ∈ (uniqByL f l).map f := by
      simp only [List.mem_map, Function.comp]
      exact ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, hh _ _ e⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, by rw [e]⟩⟩
    by_cases hm : f x ∈ (uniqByL f l).map f
    · have hm' := this.2 hm
      simp only [hm, hm', ite_true]
    · have hm' : (h ∘ f) x ∉ (uniqByL f l).map (h ∘ f) := fun h' => hm (this.1 h')
      simp only [hm, hm', ite_false]

/-! ## ブロックつきの Array#uniq -/

theorem builtinEnumTarget_arrUniq : builtinEnumTarget? "Array#uniq&" = some (aryUniqM, true) := by
  with_unfolding_all rfl

/-- **組み込みの Array の `uniq`（ブロックつき）**: ブロックが状態を変えずに要素 `x` について Hash のキーにできる値（`hashKeyOk`:
Integer・String・Symbol・nil・true・false）`q x` を返すなら、`uniq { ... }` は、キー `q x` がはじめて出た要素だけを残した列
`uniqByL q xs` の新しい配列を返す。出力は変えず、ヒープは末尾が伸びる（長さが2以上なら、作業用の Hash と結果の配列）だけ。 -/
theorem arr_uniq_blk_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#uniq&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s))
    (hkey : ∀ x ∈ xs, hashKeyOk (q x) = true) :
    ∃ t a, table ms (k + 1) (blockName (methodKey "Array" "uniq")) [.ref "Array" b] c st =
      (.ok (.ref "Array" a), { st with heap := st.heap ++ t }) ∧ arrGet (st.heap ++ t) a = some (uniqByL q xs) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_arrUniq, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [aryUniqM, enumUniqE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, enumPushE]
  generalize hB : Expr.ite _ _ _ = B
  have key : ∃ t a S, denote (table ms k) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } =
      (.ok (.ref "Array" a), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ t ∧ S.frames = st.frames ∧
        arrGet (st.heap ++ t) a = some (uniqByL q xs) := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, denoteArgs_nil, denoteArgs_cons,
      dispatch, dispatchO, enumFallback, builtinEnumPlainNames, arraySendO, ha, blockMarker]
    by_cases hs : (xs.length : Int) ≤ 1
    · refine ⟨[.arr xs], st.heap.length,
        { env := [("%block", Value.bool true), ("self", .ref "Array" b)], out := st.out, heap := st.heap ++ [.arr xs],
          frames := st.frames }, ?_⟩
      have hs' : xs.length ≤ 1 := by omega
      simp [hs, allocO, uniqByL_short q hs']
    · simp only [hs, ite_false]
      simp [hashLit, hashLitO, hashPairs, arrLit, allocO, enumS, enumR, Env.lookup, List.lookup, hashKeyOk]
      rw [sendBlock_array]
      generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] _).run ws c s) = BK
      let L := st.heap.length
      let U : Nat → List Value := fun i => uniqByL q (xs.take i)
      let I : Nat → St → Prop := fun i s =>
        s.heap = st.heap ++ [.hash (((U i).map q).map (fun y => (y, .bool true))) .nil 0, .arr (U i)] ∧ s.out = st.out ∧
        s.frames = st.frames ∧ List.lookup "%r" s.env = some (.ref "Array" (L + 1)) ∧
        List.lookup "%s" s.env = some (.ref "Hash" L) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
        List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
      have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK [xs[i]] s = (.ok v, s') ∧ I (i + 1) s' := by
        intro i hi s ⟨hsh, hso, hsf, hr, hS, hm, hx, hy, hc'⟩
        subst hBK
        have hxi : xs[i] ∈ xs := List.getElem_mem hi
        have hk := hkey _ hxi
        have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf
        have hm1 : List.lookup blockMarker (s.env.set "%x" xs[i]) = some (.bool true) := by
          rw [lookup_set_ne _ _ (by decide)]; exact hm
        have hS2 : List.lookup "%s" ((s.env.set "%x" xs[i]).set "%y" (q xs[i])) = some (.ref "Hash" L) := by
          rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hS
        have hr2 : List.lookup "%r" ((s.env.set "%x" xs[i]).set "%y" (q xs[i])) = some (.ref "Array" (L + 1)) := by
          rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr
        have hhg : hashGet s.heap L = some (((U i).map q).map (fun y => (y, .bool true)), .nil, 0) := by
          rw [hsh]; simp [hashGet, L]
        simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, enumR, denoteArgs_cons, denoteArgs_nil, denote,
          Env.lookup_set_self, var, blockGivenM_run, hm1, env_lookup_eq, lookup_set_self, yieldM, yieldO, hc, hq',
          dispatch, dispatchO, enumFallback, builtinEnumPlainNames, hashSendO, hhg, hk, lookup_map_pair, hS2, hr2]
        have hx2 : List.lookup "%x" ((s.env.set "%x" xs[i]).set "%y" (q xs[i])) = some xs[i] := by
          rw [lookup_set_ne _ _ (by decide), lookup_set_self]
        have hU : U (i + 1) = if q xs[i] ∈ (U i).map q then U i else U i ++ [xs[i]] := by
          simp only [U]; rw [take_succ_snoc hi, uniqByL_snoc]
        have hm' : List.lookup "%block" s.env = some (.bool true) := hm
        have hlk : List.lookup (q xs[i]) (List.map ((fun y => (y, Value.bool true)) ∘ q) (U i)) =
            if q xs[i] ∈ (U i).map q then some (.bool true) else none := by
          rw [← List.map_map, lookup_map_pair]
        simp only [hlk]
        by_cases hmem : q xs[i] ∈ (U i).map q
        · simp only [hmem, ite_true]
          simp [handleO, excO]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsh, hU]; simp [hmem]
          all_goals simp only [restoreVars, hx, hy, hc']
          all_goals simp only [lookup_filter_ite, lookup_set_ite]
          all_goals simp [hr, hS, hm', blockMarker]
        · simp only [hmem, ite_false]
          have hins : hashInsert (List.map ((fun y => (y, Value.bool true)) ∘ q) (U i)) (q xs[i]) (.bool true) =
              ((((U i).map q) ++ [q xs[i]]).map (fun y => (y, Value.bool true))) := by
            simp [hashInsert, hlk, hmem]
          simp only [hx2, hins, St.setHeap, hsh, Option.getD_some]
          simp only [L]
          simp only [heap_set_pair1]
          simp [arraySendO, St.setHeap, heap_set_pair2, handleO, excO]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hU]; simp [hmem]
          all_goals simp only [restoreVars, hx, hy, hc']
          all_goals simp only [lookup_filter_ite, lookup_set_ite]
          all_goals simp [hr, hS, hm', blockMarker]
      let E0 : Env := [("%r", Value.ref "Array" (L + 1)), ("%s", Value.ref "Hash" L), ("%block", Value.bool true),
        ("self", Value.ref "Array" b)]
      have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0, .arr []], frames := st.frames } :=
        ⟨by simp [U, uniqByL, uniqByAcc], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨s', h, hsh, hso, hsf, hr, -⟩ :=
        each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact arrGet_append_left ha) hstep hfuel h0
      simp only [E0, L] at h
      rw [h]
      refine ⟨[.hash (((U xs.length).map q).map (fun y => (y, .bool true))) .nil 0, .arr (U xs.length)], L + 1, s', ?_⟩
      simp [bindO, hr, hso, hsh, hsf, U, L]
  obtain ⟨t, a, S, h1, h2, h3, h4, h5⟩ := key
  refine ⟨t, a, ?_, h5⟩
  rw [h1]; cases S; simp_all

/-! ## ブロックつきの Array#delete -/

theorem builtinEnumTarget_arrDeleteBlk : builtinEnumTarget? "Array#delete&" = some (aryDeleteBlkM, true) := by
  with_unfolding_all rfl

/-- **Integer の配列のブロックつきの `delete(n)`**: `n` が要素にあれば、ブロックを呼ばずに `n` に等しい要素を全部取り除いた列を
その番地に書いて `n` を返す。なければ、ブロックに `n` を渡し、（状態を変えない）ブロックの値 `w` を返す。 -/
theorem arr_delete_blk_int_call {ms : Methods} {k b : Nat} {ns : List Int} {n : Int} {w : Value} {c : Ctx} {st : St} {ub : Blk}
    (hms : NoDef ms "Array#delete&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some (ns.map .int))
    (hq : ∀ s, s.frames = st.frames → ub [.int n] s = (.ok w, s)) :
    table ms (k + 1) (blockName (methodKey "Array" "delete")) [.ref "Array" b, .int n] c st =
      if n ∈ ns then (.ok (.int n), st.setHeap b (.arr ((ns.filter (fun x => decide (x ≠ n))).map .int))) else (.ok w, st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_arrDeleteBlk, invokeBuiltinO, invokeBlockO, Methods.find?]
  have hinc := arr_include_ints_run (mode := c.mode)
    (st := { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b), (cmpA, Value.int n)], out := st.out, heap := st.heap, frames := st.frames }) rfl ha n
  have hdel := arr_delete_int_run (mode := c.mode)
    (st := { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b), (cmpA, Value.int n)], out := st.out, heap := st.heap, frames := st.frames }) rfl ha n
  simp [aryDeleteBlkM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup,
    selfKey, cmpA, blockMarker, denoteArgs_nil, denoteArgs_cons, dispatch, dispatchO, enumFallback, builtinEnumPlainNames, var]
  simp [selfKey, cmpA, blockMarker] at hinc hdel
  rw [hinc]
  by_cases hn : n ∈ ns
  · simp [hn] at hdel
    simp [hn, bindO, Value.truthy, List.lookup, hdel]
    cases st; simp [St.setHeap]
  · simp [hn, bindO, Value.truthy, List.lookup, yieldM, yieldO, hc, hq, blockMarker]

/-! ## Array#shift -/

/-- **`shift`**: 先頭の要素を取り除いた列をその番地に書いて先頭の要素を返す。空なら状態を変えずに nil。 -/
theorem arr_shift_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs) :
    arraySendO mode a "shift" [] st =
      match xs with
      | x :: ys => (.ok x, st.setHeap a (.arr ys))
      | [] => (.ok .nil, st) := by
  cases xs <;> simp [arraySendO, h]

/-- **`shift(n)`**（`n ≥ 0`）: 先頭の `n` 個の新しい配列をヒープの末尾に作り、残りの列をその番地に書く。 -/
theorem arr_shift_n_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs) {n : Nat} :
    arraySendO mode a "shift" [.int n] st =
      allocO "Array" (.arr (xs.take n)) (st.setHeap a (.arr (xs.drop n))) := by
  have : ¬ ((n : Int) < 0) := by omega
  simp [arraySendO, h, this]

/-- **`shift(n)`**（`n < 0`）: ArgumentError。 -/
theorem arr_shift_neg_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs) {n : Int}
    (hn : n < 0) :
    arraySendO mode a "shift" [.int n] st = (.error (.exc "ArgumentError" "negative array size"), st) := by
  simp [arraySendO, h, hn]

end SpinelSem
