import SpinelSem.FindIndexValLemmas
import SpinelSem.HashEqLemmas
import SpinelSem.BuiltinLemmas

/-!
# 段階77: Array#index・Array#delete・Array#uniq・Array#- の一般の仕様

docs/decisions/2026-12-03-array-index-delete-uniq.md。

- `arr_index_val_call`・`arr_index_int_call`・`arr_index_call`: Array#index（CRuby 4.0.4 では `find_index` と同じ `rb_ary_index`）。
  意味論の本体は Enumerable#find_index と同じ `enumFindIndexE` なので、段階46・59 の `find_index` の証明と同じ形で示す
- `deleteEqE_ints`・`arr_delete_int_run`: Integer の配列の `delete(n)`。`n` を取り除いた列をその番地に書き、`n` があれば `n`、なければ
  nil を返す（なければ配列を書き換えない）
- `arr_diff_run`・`arr_diff_ints`: 配列どうしの `-`。要素がどれも `eqlPlain`（Integer・String・Symbol・nil・true・false）なら、
  右辺にない左辺の要素を順に並べた新しい配列
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-! ## Array#index -/

theorem builtinEnumTarget_arrIndexNB :
    builtinEnumTarget? "Array#index" = some (aryIndexM, false) := by
  with_unfolding_all rfl

theorem builtinEnumTarget_arrIndex :
    builtinEnumTarget? "Array#index&" = some (aryIndexM, true) := by
  with_unfolding_all rfl

/-- **組み込みの Array の `index(obj)`（値を渡す形、ブロックなし）**: 各要素 `x` について、`x == obj` の比べ方（`binopM`）が
状態を変えずに `q x` を返すなら、`index(obj)` は `q x` が真になる最初の要素の添字（なければ nil）を返し、状態を変えない。
添字 `%i` を1ずつ足すので、Spinel のモードでは要素の数が `2^63 - 1` より小さいことを前提にする。 -/
theorem arr_index_val_call {ms : Methods} {k b : Nat} {xs : List Value} {v : Value} {c : Ctx} {st : St} {q : Value → Value}
    (hms : NoDef ms "Array#index") (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hq : ∀ x ∈ xs, ∀ (call : Callee) (c' : Ctx) s, c'.mode = c.mode → binopM call .eq x v c' s = (.ok (q x), s)) :
    table ms (k + 2) (methodKey "Array" "index") [.ref "Array" b, v] c st =
      (.ok (idxVal (xs.findIdx? (fun x => (q x).truthy))), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hfits := fits_of_n hmode
  have hf0 : Fits c.mode 0 := by have := hfits 0 (by omega); simpa using this
  have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrIndexNB, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [aryIndexM, enumFindIndexE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(selfKey, Value.ref "Array" b), (cmpA, v)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (idxVal (xs.findIdx? (fun x => (q x).truthy))), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, enumI, denoteArgs_nil,
      blockGivenM_run, blockMarker, lit_run hf0]
    rw [sendBlock_array]
    generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] _).run ws c s) = BK
    let p : Value → Bool := fun x => (q x).truthy
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some .nil ∧ List.lookup "%i" s.env = some (.int i) ∧ List.lookup "%a" s.env = some v ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (xs.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (idxVal (xs.findIdx? p))
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ w s', BK [xs[i]] s = (.ok w, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK [xs[i]] s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hI, hA, hx, hy, hc', hnf⟩
      subst hBK
      have hI1 : List.lookup "%i" (s.env.set "%x" xs[i]) = some (.int i) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hI
      have hA1 : List.lookup "%a" (s.env.set "%x" xs[i]) = some v := by
        rw [lookup_set_ne _ _ (by decide)]; exact hA
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hfi : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
      have hq' := fun s => hq _ hxi (table ms (k + 1)) c s rfl
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, enumR, enumI, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, var, env_lookup_eq, lookup_set_self, hI1, hA1, hq', binop, binopO, lit_run hf1, evalBinOp_add hfi]
      by_cases hp : (q xs[i]).truthy = true
      · right
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        simp only [findIdx?_of_take_none hi hnf hp, idxVal, Option.map_some, Option.getD_some, restoreVars, hx, hy, hc']
        simp only [lookup_filter_ite, lookup_set_ite]; simp
      · left
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp only [restoreVars, hx, hy, hc'] <;>
          simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hr, hA]
    let E0 : Env := [("%r", Value.nil), ("%i", Value.int 0), ("self", Value.ref "Array" b), ("%a", v)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, -, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [E0] at h
      rw [h]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hidx : xs.findIdx? p = none := findIdx?_none_of_find_none hnone
      simp only [p] at hidx
      simp [bindO, hr, hidx, idxVal, hsh, hso, hsf]
    · simp only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, p]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

/-- **Integer の配列の `index(n)`**: Integer の配列 `xs` と Integer `n` なら、`index(n)` は `n` と等しい最初の要素の添字
（なければ nil）を返し、状態を変えない。 -/
theorem arr_index_int_call {ms : Methods} {k b : Nat} {xs : List Int} {n : Int} {c : Ctx} {st : St}
    (hms : NoDef ms "Array#index") (ha : arrGet st.heap b = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807) :
    table ms (k + 2) (methodKey "Array" "index") [.ref "Array" b, .int n] c st =
      (.ok (idxVal (xs.findIdx? (fun x => decide (x = n)))), st) := by
  let q : Value → Value := fun x => match x with
    | .int a => .bool (decide (a = n))
    | _ => .nil
  have h := arr_index_val_call (k := k) (v := .int n) (q := q) hms ha (by simpa using hfuel) (by simpa using hmode) (by
    intro x hx call c' s hc
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    rw [binopM_int _ _ _ _ (by intro d y h; cases h)]
    simp [binop, binopO, hc, evalBinOp_eq, liftE, q])
  rw [h, List.findIdx?_map]
  have hf : ((fun x => (q x).truthy) ∘ Value.int) = (fun x : Int => decide (x = n)) := by
    funext x; by_cases hx : x = n <;> simp [q, Value.truthy, hx]
  rw [hf]

/-- **組み込みの Array の `index`（ブロックつき）**: ブロックが状態を変えずに要素 `x` について `q x` を返すなら、`index` は
`q x` が真になる最初の要素の添字（なければ nil）を返し、状態を変えない。添字 `%i` を1ずつ足すので、Spinel のモードでは要素の数が
`2^63 - 1` より小さいことを前提にする（CRuby のモードでは前提なし）。 -/
theorem arr_index_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#index&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "index")) [.ref "Array" b] c st =
      (.ok (idxVal (xs.findIdx? (fun x => (q x).truthy))), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hfits := fits_of_n hmode
  have hf0 : Fits c.mode 0 := by have := hfits 0 (by omega); simpa using this
  have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_arrIndex, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [aryIndexM, enumFindIndexE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (idxVal (xs.findIdx? (fun x => (q x).truthy))), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, enumI, denoteArgs_nil,
      blockGivenM_run, blockMarker, lit_run hf0]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let p : Value → Bool := fun x => (q x).truthy
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some .nil ∧ List.lookup "%i" s.env = some (.int i) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (xs.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (idxVal (xs.findIdx? p))
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hI, hm, hx, hy, hc', hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hI1 : List.lookup "%i" (s.env.set "%x" xs[i]) = some (.int i) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hI
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hfi : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf hsh
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, enumR, enumI, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self, hI1, binop, binopO, lit_run hf1, evalBinOp_add hfi]
      by_cases hp : (q xs[i]).truthy = true
      · right
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        simp only [findIdx?_of_take_none hi hnf hp, idxVal, Option.map_some, Option.getD_some, restoreVars, hx, hy, hc']
        simp only [lookup_filter_ite, lookup_set_ite]; simp
      · left
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp only [restoreVars, hx, hy, hc'] <;>
          simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hr, hm, blockMarker] <;> simp [blockMarker] at hm <;> exact hm
    let E0 : Env := [("%r", Value.nil), ("%i", Value.int 0), ("%a", Value.nil), ("%u", Value.bool true),
      ("%block", Value.bool true), ("self", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, -, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hidx : xs.findIdx? p = none := findIdx?_none_of_find_none hnone
      simp only [p] at hidx
      simp [bindO, hr, hidx, idxVal, hsh, hso, hsf]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, p]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

/-! ## Array#delete -/

/-- Integer の配列から Integer `n` を `delete` するときの比べ方の結果: `n` に等しくない要素を順に残した列と、`n` があれば `n`。 -/
theorem deleteEqE_ints {mode : IntMode} {hp : Heap} (n : Int) : ∀ ns : List Int,
    deleteEqE mode hp (.int n) (ns.map .int) =
      .ok ((ns.filter (fun x => decide (x ≠ n))).map .int, if n ∈ ns then some (.int n) else none)
  | [] => rfl
  | x :: ns => by
    simp only [List.map_cons, deleteEqE, delEqE, evalBinOp_eq, deleteEqE_ints n ns]
    by_cases h : x = n
    · subst h; by_cases hm : x ∈ ns <;> simp [Value.truthy, Except.map, hm]
    · have h' : ¬ n = x := fun e => h e.symm
      simp [h, h', Value.truthy, Except.map]

/-- **Integer の配列の `delete(n)`**（ブロックなし）: `n` が要素にあれば、`n` に等しい要素を全部取り除いた列をその番地に書いて `n` を
返す。なければ状態を変えずに nil を返す。 -/
theorem arr_delete_int_run {mode : IntMode} {st : St} {a : Nat} {ns : List Int} {hp : Heap} (hh : st.heap = hp)
    (h : arrGet hp a = some (ns.map .int)) (n : Int) :
    arraySendO mode a "delete" [.int n] st =
      if n ∈ ns then (.ok (.int n), st.setHeap a (.arr ((ns.filter (fun x => decide (x ≠ n))).map .int))) else (.ok .nil, st) := by
  subst hh
  by_cases hn : n ∈ ns <;> simp [arraySendO, h, deleteEqE_ints, hn]

/-! ## Array#- -/

/-- **配列どうしの `-`**: 要素がどれも `eqlPlain`（Integer・String・Symbol・nil・true・false）なら、`a - b` は右辺にない左辺の要素を
順に並べた新しい配列をヒープの末尾に作る。 -/
theorem arr_diff_run {mode : IntMode} {st : St} {a b : Nat} {xs ys : List Value} (ha : arrGet st.heap a = some xs)
    (hb : arrGet st.heap b = some ys) (hx : xs.all eqlPlain = true) (hy : ys.all eqlPlain = true) :
    binopO mode .sub (.ref "Array" a) (.ref "Array" b) st = allocO "Array" (.arr (xs.filter (fun x => !ys.contains x))) st := by
  by_cases hn : ys = []
  · subst hn
    have : xs.filter (fun _ => true) = xs := List.filter_eq_self.2 (by simp)
    simp [binopO, arrDiffO, ha, hb, this]
  · simp [binopO, arrDiffO, ha, hb, hx, hy, hn]

/-- **Integer の配列どうしの `-`**: `a - b` は、`ms` にない `ns` の要素を順に並べた新しい配列。 -/
theorem arr_diff_ints {mode : IntMode} {st : St} {a b : Nat} {ns ms : List Int} (ha : arrGet st.heap a = some (ns.map .int))
    (hb : arrGet st.heap b = some (ms.map .int)) :
    binopO mode .sub (.ref "Array" a) (.ref "Array" b) st =
      allocO "Array" (.arr ((ns.filter (fun x => decide (x ∉ ms))).map .int)) st := by
  rw [arr_diff_run ha hb (by simp [List.all_map, eqlPlain]) (by simp [List.all_map, eqlPlain])]
  rw [List.filter_map]
  have hf : ((fun x => !(List.map Value.int ms).contains x) ∘ Value.int) = (fun x : Int => decide (x ∉ ms)) := by
    funext x; simp [Function.comp]
  rw [hf]

/-! ## Array#uniq -/

/-- 前から見て、はじめて出た要素だけを残した列（`Array#uniq` の結果）。 -/
def uniqL {α : Type} [DecidableEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []

theorem uniqAux_mem {α : Type} [DecidableEq α] (x : α) : ∀ (l acc : List α),
    x ∈ l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) acc ↔ x ∈ acc ∨ x ∈ l
  | [], acc => by simp
  | y :: l, acc => by
    simp only [List.foldl_cons]
    rw [uniqAux_mem x l]
    by_cases hy : y ∈ acc
    · simp only [hy, ite_true, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl h
        · subst h; exact .inl hy
        · exact .inr h
    · simp only [hy, ite_false, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
      constructor
      · rintro ((h | h) | h)
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr h

theorem uniqAux_nodup {α : Type} [DecidableEq α] : ∀ (l acc : List α), acc.Nodup →
    (l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) acc).Nodup
  | [], acc, h => by simpa using h
  | y :: l, acc, h => by
    simp only [List.foldl_cons]
    apply uniqAux_nodup l
    by_cases hy : y ∈ acc
    · simpa [hy] using h
    · simp only [hy, ite_false]
      rw [List.nodup_append]
      refine ⟨h, by simp, ?_⟩
      intro a ha b hb
      simp at hb; subst hb
      intro e; subst e; exact hy ha

/-- `uniqL l` の要素は `l` の要素と同じ。 -/
theorem mem_uniqL {α : Type} [DecidableEq α] {x : α} {l : List α} : x ∈ uniqL l ↔ x ∈ l := by
  simp [uniqL, uniqAux_mem]

/-- `uniqL l` には同じ要素が2度出ない。 -/
theorem uniqL_nodup {α : Type} [DecidableEq α] (l : List α) : (uniqL l).Nodup :=
  uniqAux_nodup l [] List.nodup_nil

theorem uniqAux_map {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (hf : ∀ a b, f a = f b → a = b) :
    ∀ (l acc : List α), (l.map f).foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) (acc.map f) =
      (l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) acc).map f
  | [], acc => by simp
  | y :: l, acc => by
    simp only [List.map_cons, List.foldl_cons]
    have hm : (f y ∈ acc.map f) ↔ y ∈ acc := by
      constructor
      · intro h; obtain ⟨a, ha, he⟩ := List.mem_map.1 h; rw [← hf _ _ he]; exact ha
      · intro h; exact List.mem_map.2 ⟨y, h, rfl⟩
    by_cases hy : y ∈ acc
    · have : f y ∈ acc.map f := hm.2 hy
      simp only [this, hy, ite_true]; exact uniqAux_map f hf l acc
    · have : f y ∉ acc.map f := fun h => hy (hm.1 h)
      simp only [this, hy, ite_false]
      have := uniqAux_map f hf l (acc ++ [y])
      simpa using this

/-- Integer の配列の `uniqL` は、Integer の列の `uniqL` を値にしたもの。 -/
theorem uniqL_map_int (ns : List Int) : uniqL (ns.map Value.int) = (uniqL ns).map Value.int := by
  have := uniqAux_map Value.int (fun a b h => Value.int.inj h) ns []
  simpa [uniqL] using this

theorem uniqL_short {α : Type} [DecidableEq α] {xs : List α} (h : xs.length ≤ 1) : uniqL xs = xs := by
  match xs, h with
  | [], _ => rfl
  | [x], _ => simp [uniqL]

theorem uniqL_snoc {α : Type} [DecidableEq α] (l : List α) (x : α) :
    uniqL (l ++ [x]) = if x ∈ uniqL l then uniqL l else uniqL l ++ [x] := by
  unfold uniqL; rw [List.foldl_append]; rfl

theorem lookup_map_pair (U : List Value) (w x : Value) :
    (U.map (fun y => (y, w))).lookup x = if x ∈ U then some w else none := by
  induction U with
  | nil => simp
  | cons y U ih =>
    simp only [List.map_cons, List.lookup, List.mem_cons]
    by_cases h : x = y
    · subst h; simp
    · have : (x == y) = false := by simp [h]
      simp [this, ih, h]

theorem heap_set_pair1 {h : Heap} {o o' p : HeapObj} : (h ++ [o, p]).set h.length o' = h ++ [o', p] := by
  simp [List.set_append_right]

theorem heap_set_pair2 {h : Heap} {o p p' : HeapObj} : (h ++ [o, p]).set (h.length + 1) p' = h ++ [o, p'] := by
  rw [List.set_append_right _ _ (by omega)]
  simp

@[simp] theorem arrGet_pair2 {h : Heap} {o : HeapObj} {ys : List Value} : arrGet (h ++ [o, .arr ys]) (h.length + 1) = some ys := by
  simp [arrGet]

theorem builtinEnumTarget_arrUniqNB : builtinEnumTarget? "Array#uniq" = some (aryUniqM, false) := by
  with_unfolding_all rfl

/-- **組み込みの Array の `uniq`**（ブロックなし。`rb_ary_uniq`）: 要素がどれも Hash のキーにできる値（`hashKeyOk`: Integer・String・
Symbol）なら、`uniq` は前から見てはじめて出た要素だけを残した列 `uniqL xs` の新しい配列を返す。出力は変えず、ヒープは末尾が伸びる
（長さが2以上なら、作業用の Hash と結果の配列）だけ。 -/
theorem arr_uniq_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St}
    (hms : NoDef ms "Array#uniq") (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hkey : ∀ x ∈ xs, hashKeyOk x = true) :
    ∃ t a, table ms (k + 1) (methodKey "Array" "uniq") [.ref "Array" b] c st =
      (.ok (.ref "Array" a), { st with heap := st.heap ++ t }) ∧ arrGet (st.heap ++ t) a = some (uniqL xs) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrUniqNB, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [aryUniqM, enumUniqE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, enumPushE]
  generalize hB : Expr.ite _ _ _ = B
  have key : ∃ t a S, denote (table ms k) B c { env := [(selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } =
      (.ok (.ref "Array" a), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ t ∧ arrGet (st.heap ++ t) a = some (uniqL xs) := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, denoteArgs_nil, denoteArgs_cons,
      dispatch, dispatchO, enumFallback, builtinEnumPlainNames, arraySendO, ha]
    by_cases hs : (xs.length : Int) ≤ 1
    · refine ⟨[.arr xs], st.heap.length,
        { env := [("self", .ref "Array" b)], out := st.out, heap := st.heap ++ [.arr xs], frames := st.frames }, ?_⟩
      have hs' : xs.length ≤ 1 := by omega
      simp [hs, allocO, uniqL_short hs']
    · simp only [hs, ite_false]
      simp [hashLit, hashLitO, hashPairs, arrLit, allocO, enumS, enumR, Env.lookup, List.lookup, hashKeyOk]
      rw [sendBlock_array]
      generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] _).run ws c s) = BK
      let L := st.heap.length
      let U : Nat → List Value := fun i => uniqL (xs.take i)
      let I : Nat → St → Prop := fun i s =>
        s.heap = st.heap ++ [.hash ((U i).map (fun y => (y, .bool true))) .nil 0, .arr (U i)] ∧ s.out = st.out ∧
        s.frames = st.frames ∧ List.lookup "%r" s.env = some (.ref "Array" (L + 1)) ∧
        List.lookup "%s" s.env = some (.ref "Hash" L) ∧ List.lookup blockMarker s.env = none ∧
        List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
      have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK [xs[i]] s = (.ok v, s') ∧ I (i + 1) s' := by
        intro i hi s ⟨hsh, hso, hsf, hr, hS, hm, hx, hy, hc'⟩
        subst hBK
        have hxi : xs[i] ∈ xs := List.getElem_mem hi
        have hk := hkey _ hxi
        have hm1 : List.lookup blockMarker (s.env.set "%x" xs[i]) = none := by
          rw [lookup_set_ne _ _ (by decide)]; exact hm
        have hS2 : List.lookup "%s" ((s.env.set "%x" xs[i]).set "%y" xs[i]) = some (.ref "Hash" L) := by
          rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hS
        have hr2 : List.lookup "%r" ((s.env.set "%x" xs[i]).set "%y" xs[i]) = some (.ref "Array" (L + 1)) := by
          rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr
        have hhg : hashGet s.heap L = some ((U i).map (fun y => (y, .bool true)), .nil, 0) := by
          rw [hsh]; simp [hashGet, L]
        simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, enumR, denoteArgs_cons, denoteArgs_nil, denote,
          Env.lookup_set_self, var, blockGivenM_run, hm1, env_lookup_eq, lookup_set_self, dispatch, dispatchO, enumFallback,
          builtinEnumPlainNames, hashSendO, hhg, hk, lookup_map_pair, hS2, hr2]
        have hx2 : List.lookup "%x" ((s.env.set "%x" xs[i]).set "%y" xs[i]) = some xs[i] := by
          rw [lookup_set_ne _ _ (by decide), lookup_set_self]
        have hU : U (i + 1) = if xs[i] ∈ U i then U i else U i ++ [xs[i]] := by
          simp only [U]; rw [take_succ_snoc hi, uniqL_snoc]
        have hm' : List.lookup "%block" s.env = none := hm
        by_cases hmem : xs[i] ∈ U i
        · simp only [hmem, ite_true]
          simp [handleO, excO]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsh, hU]; simp [hmem]
          all_goals simp only [restoreVars, hx, hy, hc']
          all_goals simp only [lookup_filter_ite, lookup_set_ite]
          all_goals simp [hr, hS, hm', blockMarker]
        · simp only [hmem, ite_false]
          have hins : hashInsert ((U i).map (fun y => (y, Value.bool true))) xs[i] (.bool true) =
              ((U i ++ [xs[i]]).map (fun y => (y, Value.bool true))) := by
            simp [hashInsert, lookup_map_pair, hmem]
          simp only [hx2, hins, St.setHeap, hsh, Option.getD_some]
          simp only [L]
          simp only [heap_set_pair1]
          simp [arraySendO, St.setHeap, heap_set_pair2, handleO, excO]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hU]; simp [hmem]
          all_goals simp only [restoreVars, hx, hy, hc']
          all_goals simp only [lookup_filter_ite, lookup_set_ite]
          all_goals simp [hr, hS, hm', blockMarker]
          all_goals simp only [restoreVars, hx, hy, hc']
          all_goals simp only [lookup_filter_ite, lookup_set_ite]
          all_goals simp [hr, hS, hm', blockMarker]
      let E0 : Env := [("%r", Value.ref "Array" (L + 1)), ("%s", Value.ref "Hash" L), ("self", Value.ref "Array" b)]
      have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0, .arr []], frames := st.frames } :=
        ⟨by simp [U, uniqL], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨s', h, hsh, hso, hsf, hr, -⟩ :=
        each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact arrGet_append_left ha) hstep hfuel h0
      simp only [E0, L] at h
      rw [h]
      refine ⟨[.hash ((U xs.length).map (fun y => (y, .bool true))) .nil 0, .arr (U xs.length)], L + 1, s', ?_⟩
      simp [bindO, hr, hso, hsh, U, L]
  obtain ⟨t, a, S, h1, h2, h3, h4⟩ := key
  refine ⟨t, a, ?_, h4⟩
  rw [h1]; cases S; simp_all

end SpinelSem
