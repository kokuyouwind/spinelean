import SpinelSem.RangeHashFindLemmas
import SpinelSem.WithIndexLemmas

/-!
# 段階58: 組み込みの Array・Range・Hash の `all?`・`none?`・`find_index`（ブロックつき）の一般の仕様

docs/decisions/2026-12-03-all-none-find-index.md。段階54・57 の `arr_find_call`・`range_find_call`・`hash_find_call` などと同じ形で、
Enumerable の本体（`builtinEnumTable` の `Array#all?` など）が動かす `all?`・`none?`・`find_index` の仕様を示す。

- `all?`: ブロックの値が偽になった最初の要素で `break` して false、最後まで真なら true
- `none?`: ブロックの値が真になった最初の要素で `break` して false、最後まで偽なら true
- `find_index`: ブロックの値が真になった最初の要素の添字（なければ nil）。添字 `%i` を1ずつ足すので、Spinel のモードでは
  添字が整数のモードに収まること（要素の数が 2^63 - 1 より小さいこと）を前提にする
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

theorem all_of_find_not_none {xs : List α} {p : α → Bool} (h : xs.find? (fun x => !p x) = none) : xs.all p = true := by
  rw [List.all_eq_true]; intro x hx; have := List.find?_eq_none.1 h x hx; simpa using this

theorem all_false_of_mem {xs : List α} {p : α → Bool} {x : α} (hx : x ∈ xs) (hp : p x = false) : xs.all p = false := by
  rw [List.all_eq_false]; exact ⟨x, hx, by simp [hp]⟩

theorem any_false_of_find_none {xs : List α} {p : α → Bool} (h : xs.find? p = none) : xs.any p = false := by
  rw [List.any_eq_false]; intro x hx; have := List.find?_eq_none.1 h x hx; simpa using this

/-- `find?` が最初の `i` 個に見つからず `i` 番目で見つかるなら、`findIdx?` は `i`。 -/
theorem findIdx?_of_take_none {xs : List α} {p : α → Bool} {i : Nat} (hi : i < xs.length)
    (hn : (xs.take i).find? p = none) (hp : p xs[i] = true) : xs.findIdx? p = some i := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hi, hp, fun j hj => ?_⟩
  have hj' : xs[j] ∈ xs.take i := by
    rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp⟩
  have := List.find?_eq_none.1 hn _ hj'
  simpa using this

theorem findIdx?_none_of_find_none {xs : List α} {p : α → Bool} (h : xs.find? p = none) : xs.findIdx? p = none := by
  rw [List.findIdx?_eq_none_iff]; intro x hx; have := List.find?_eq_none.1 h x hx; simpa using this

/-- `all?`・`none?`・`find_index` の本体（`enumerableMethods` の中のものと同じ。定理の主張で名前で指すために置く）。 -/
def enumAllM (c : String) : MethodDef :=
  enumPredM c "all?" (.bool true) (.ite enumCondE .nil (.seq (.assign enumR (.bool false)) (.brk .nil)))
def enumNoneM (c : String) : MethodDef :=
  enumPredM c "none?" (.bool true) (.ite enumCondE (.seq (.assign enumR (.bool false)) (.brk .nil)) .nil)
def enumFindIndexM (c : String) : MethodDef :=
  enumMethod c "find_index" [cmpA] [enumOptU] (.seq (.assign enumI (.int 0)) (.ite (.var enumU)
     (enumNeedBlockE "find_index" (enumFoldE .nil
       (.ite (.yield [.var enumX]) (.seq (.assign enumR (.var enumI)) (.brk .nil)) (.assign enumI (.binop .add (.var enumI) (.int 1))))))
     (.ite .blockGiven (outOfModelE "Enumerable#find_index with both a value and a block") (enumFoldE .nil
       (.ite (.opCall .eq (.var enumX) (.var cmpA)) (.seq (.assign enumR (.var enumI)) (.brk .nil))
         (.assign enumI (.binop .add (.var enumI) (.int 1))))))))

/-! ## include Enumerable したクラス（`each` の高階の仕様 `EachStops`） -/

/-- **`all?` の一般の仕様**（Enumerable#all?、ブロックつき・パターンなし）: `each` が値 `xs` を順に渡し（`EachStops`）、ブロックが状態を
変えずに `q x` を返すなら、`all?` は全部の要素で `q x` が真かを返し、状態を変えない。偽になったところで `break` する。 -/
theorem enum_all_call {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs : List Value} {c : Ctx}
    {st : St} {ub : Blk} {q : Value → Value}
    (hn : ms.find? (blockName (methodKey C "all?")) = none)
    (ht : blockTarget? ms (blockName (methodKey C "all?")) = some (methodKey C "all?"))
    (hf : ms.find? (methodKey C "all?") = some (enumAllM C))
    (hc : c.blk = some ub)
    (he : EachStops ms k C (.obj C fs) xs c)
    (hq : ∀ x ∈ xs, ∀ s, ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey C "all?")) [.obj C fs] c st =
      (.ok (.bool (xs.all (fun x => (q x).truthy))), st) := by
  rw [table_succ]
  simp only [invokeO, invokeDefO, hn, ht, invokeBlockO, hf]
  simp [enumAllM, enumPredM, enumCondE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.obj C fs)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.bool (xs.all (fun x => (q x).truthy))), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockGivenM_run, blockMarker]
    rw [sendBlock_obj _ _ _ (by decide)]
    generalize hY : yieldBlkO _ _ _ = Y
    let p : Value → Bool := fun x => (q x).truthy
    let ans : Value := .bool (xs.all p)
    let E0 : Env := [("%r", Value.bool true), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.obj C fs)]
    let J : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "%r" E = some (.bool true) ∧ List.lookup blockMarker E = some (.bool true) ∧
      List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧ (xs.take i).find? (fun x => !p x) = none
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧
      ∃ E, s.frames = E :: st.frames ∧ List.lookup "%r" E = some ans
    have hE := he Y { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames } J Q
      (fun i s e h => h) ⟨rfl, rfl, E0, rfl, rfl, rfl, rfl, rfl, rfl,
        by simp⟩ ?step
    case step =>
      intro i hi s ⟨hsh, hso, E, hsf, hr, hm, hx, hy, hc', hnf⟩ _
      subst hY
      rw [yieldBlkO_cons hsf]
      have hm1 : List.lookup blockMarker (E.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      simp [blockM, yieldArgs_one, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq _ hxi, blockGivenM_run]
      by_cases hp : (q xs[i]).truthy = true
      · left
        simp only [hp, ite_true]
        simp
        have hnp : (fun x => !p x) xs[i] = false := by simp [p, hp]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, hsh, hso, _, rfl, ?_, ?_, ?_, ?_, ?_, find?_take_succ_none hi hnf hnp⟩ <;>
          simp only [restoreVars, hx, hy, hc']
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_self]
      · right
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false, breakM, RubyM.throw]
        simp
        refine ⟨_, _, ⟨rfl, rfl⟩, fun w h => Error.noConfusion h, rfl, hsh, hso, _, rfl, ?_⟩
        have hall : xs.all p = false := all_false_of_mem hxi hp'
        simp only [ans, hall, restoreVars, hx, hy, hc']
        rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self]
    obtain ⟨r, s', hcall, hcase⟩ := hE
    have hcb : { c with blk := some Y } = ({ mode := c.mode, fuel := c.fuel, blk := some Y } : Ctx) := rfl
    rw [← hcb]
    rcases hcase with ⟨v', rfl, -, -, hsh, hso, E, hsf, hr, -, -, -, -, hnf⟩ | ⟨e, rfl, he1, hsh, hso, E, hsf, hr⟩
    · rw [callBlockO_ok hcall hsf]
      have hnone : xs.find? (fun x => !p x) = none := by simpa [List.take_of_length_le] using hnf
      have hall : xs.all p = true := all_of_find_not_none hnone
      simp only [p] at hall
      simp [hr, hall, hsh, hso]
    · simp only [E0] at hcall
      simp [callBlockO, hcall, he1, popFrameO, hsf, hr, hsh, hso]
      exact ⟨_, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

/-- **`none?` の一般の仕様**（Enumerable#none?、ブロックつき・パターンなし）: 同じ前提で、`q x` が真になる要素がないかを返す。 -/
theorem enum_none_call {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs : List Value} {c : Ctx}
    {st : St} {ub : Blk} {q : Value → Value}
    (hn : ms.find? (blockName (methodKey C "none?")) = none)
    (ht : blockTarget? ms (blockName (methodKey C "none?")) = some (methodKey C "none?"))
    (hf : ms.find? (methodKey C "none?") = some (enumNoneM C))
    (hc : c.blk = some ub)
    (he : EachStops ms k C (.obj C fs) xs c)
    (hq : ∀ x ∈ xs, ∀ s, ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey C "none?")) [.obj C fs] c st =
      (.ok (.bool (!xs.any (fun x => (q x).truthy))), st) := by
  rw [table_succ]
  simp only [invokeO, invokeDefO, hn, ht, invokeBlockO, hf]
  simp [enumNoneM, enumPredM, enumCondE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.obj C fs)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.bool (!xs.any (fun x => (q x).truthy))), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockGivenM_run, blockMarker]
    rw [sendBlock_obj _ _ _ (by decide)]
    generalize hY : yieldBlkO _ _ _ = Y
    let p : Value → Bool := fun x => (q x).truthy
    let ans : Value := .bool (!xs.any p)
    let E0 : Env := [("%r", Value.bool true), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.obj C fs)]
    let J : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "%r" E = some (.bool true) ∧ List.lookup blockMarker E = some (.bool true) ∧
      List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧ (xs.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧
      ∃ E, s.frames = E :: st.frames ∧ List.lookup "%r" E = some ans
    have hE := he Y { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames } J Q
      (fun i s e h => h) ⟨rfl, rfl, E0, rfl, rfl, rfl, rfl, rfl, rfl,
        by simp⟩ ?step
    case step =>
      intro i hi s ⟨hsh, hso, E, hsf, hr, hm, hx, hy, hc', hnf⟩ _
      subst hY
      rw [yieldBlkO_cons hsf]
      have hm1 : List.lookup blockMarker (E.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      simp [blockM, yieldArgs_one, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq _ hxi, blockGivenM_run]
      by_cases hp : (q xs[i]).truthy = true
      · right
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp
        refine ⟨_, _, ⟨rfl, rfl⟩, fun w h => Error.noConfusion h, rfl, hsh, hso, _, rfl, ?_⟩
        have hany : xs.any p = true := List.any_eq_true.2 ⟨xs[i], hxi, hp⟩
        simp only [ans, hany, Bool.not_true, restoreVars, hx, hy, hc']
        rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self]
      · left
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, hsh, hso, _, rfl, ?_, ?_, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp only [restoreVars, hx, hy, hc']
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_self]
    obtain ⟨r, s', hcall, hcase⟩ := hE
    have hcb : { c with blk := some Y } = ({ mode := c.mode, fuel := c.fuel, blk := some Y } : Ctx) := rfl
    rw [← hcb]
    rcases hcase with ⟨v', rfl, -, -, hsh, hso, E, hsf, hr, -, -, -, -, hnf⟩ | ⟨e, rfl, he1, hsh, hso, E, hsf, hr⟩
    · rw [callBlockO_ok hcall hsf]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hany : xs.any p = false := by
        rw [List.any_eq_false]; intro x hx; have := List.find?_eq_none.1 hnone x hx; simpa using this
      simp only [p] at hany
      simp [hr, hany, hsh, hso]
    · simp only [E0] at hcall
      simp [callBlockO, hcall, he1, popFrameO, hsf, hr, hsh, hso]
      exact ⟨_, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

/-! ## Array -/

theorem builtinEnumTarget_arrAll :
    builtinEnumTarget? "Array#all?&" = some (enumAllM "Array", true) := by
  with_unfolding_all rfl

/-- **組み込みの Array の `all?`**: ブロックが状態を変えずに要素 `x` について `q x` を返すなら、`all?` は全部の要素で `q x` が
真かを返し、状態を変えない。偽になったところで `break` するので、それより後の要素ではブロックは動かない。 -/
theorem arr_all_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#all?&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "all?")) [.ref "Array" b] c st =
      (.ok (.bool (xs.all (fun x => (q x).truthy))), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_arrAll, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumAllM, enumPredM, enumCondE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.bool (xs.all (fun x => (q x).truthy))), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockGivenM_run, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let p : Value → Bool := fun x => (q x).truthy
    let np : Value → Bool := fun x => !p x
    let E0 : Env := [("%r", Value.bool true), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool true) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (xs.take i).find? np = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool (xs.all p))
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hx, hy, hc', hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf hsh
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var, blockGivenM_run]
      by_cases hp : (q xs[i]).truthy = true
      · left
        simp only [hp, ite_true]
        simp [handleO, excO]
        have hnp : np xs[i] = false := by simp [np, p, hp]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, ?_, ?_, find?_take_succ_none hi hnf hnp⟩ <;>
          simp only [restoreVars, hx, hy, hc']
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_self]
      · right
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        have hall : xs.all p = false := all_false_of_mem hxi hp'
        simp only [hall, restoreVars, hx, hy, hc']
        rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have hnone : xs.find? np = none := by simpa [List.take_of_length_le] using hnf
      have hall : xs.all p = true := all_of_find_not_none hnone
      simp only [p] at hall
      simp [bindO, hr, hall, hsh, hso, hsf]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, p]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

theorem builtinEnumTarget_arrNone :
    builtinEnumTarget? "Array#none?&" = some (enumNoneM "Array", true) := by
  with_unfolding_all rfl

/-- **組み込みの Array の `none?`**: ブロックが状態を変えずに要素 `x` について `q x` を返すなら、`none?` は `q x` が真になる要素が
ないかを返し、状態を変えない。真になったところで `break` する。 -/
theorem arr_none_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#none?&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "none?")) [.ref "Array" b] c st =
      (.ok (.bool (!xs.any (fun x => (q x).truthy))), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_arrNone, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumNoneM, enumPredM, enumCondE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.bool (!xs.any (fun x => (q x).truthy))), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockGivenM_run, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let p : Value → Bool := fun x => (q x).truthy
    let E0 : Env := [("%r", Value.bool true), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool true) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (xs.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool (!xs.any p))
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hx, hy, hc', hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf hsh
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var, blockGivenM_run]
      by_cases hp : (q xs[i]).truthy = true
      · right
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        have hany : xs.any p = true := List.any_eq_true.2 ⟨xs[i], hxi, hp⟩
        simp only [hany, Bool.not_true, restoreVars, hx, hy, hc']
        rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self]
      · left
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp only [restoreVars, hx, hy, hc']
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_self]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hany : xs.any p = false := any_false_of_find_none hnone
      simp only [p] at hany
      simp [bindO, hr, hany, hsh, hso, hsf]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, p]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

theorem builtinEnumTarget_arrFindIndex :
    builtinEnumTarget? "Array#find_index&" = some (enumFindIndexM "Array", true) := by
  with_unfolding_all rfl

/-- 見つけた添字を値にする（なければ nil）。 -/
def idxVal (o : Option Nat) : Value := (o.map (fun i => Value.int i)).getD .nil

/-- **組み込みの Array の `find_index`（ブロックつき）**: ブロックが状態を変えずに要素 `x` について `q x` を返すなら、`find_index` は
`q x` が真になる最初の要素の添字（なければ nil）を返し、状態を変えない。添字 `%i` を1ずつ足すので、Spinel のモードでは要素の数が
`2^63 - 1` より小さいことを前提にする（CRuby のモードでは前提なし）。 -/
theorem arr_find_index_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#find_index&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "find_index")) [.ref "Array" b] c st =
      (.ok (idxVal (xs.findIdx? (fun x => (q x).truthy))), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hfits := fits_of_n hmode
  have hf0 : Fits c.mode 0 := by have := hfits 0 (by omega); simpa using this
  have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_arrFindIndex, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumFindIndexM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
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

/-! ## Range -/

theorem builtinEnumTarget_rangeAll :
    builtinEnumTarget? "Range#all?&" = some (enumAllM "Range", true) := by
  with_unfolding_all rfl

/-- **組み込みの Range の `all?`**: ブロックが状態を変えずに要素 `x` について `q x` を返すなら、`all?` は全部の要素で `q x` が
真かを返し、状態を変えない。偽になったところで `break` するので、それより後の要素ではブロックは動かない。 -/
theorem range_all_call {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Range#all?&") (hc : c.blk = some ub) (hfuel : rangeLen lo up x < c.fuel)
    (hq : ∀ v ∈ rangeVals lo up x, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [v] s = (.ok (q v), s)) :
    table ms (k + 2) (blockName (methodKey "Range" "all?")) [.range lo up x] c st =
      (.ok (.bool ((rangeVals lo up x).all (fun v => (q v).truthy))), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_rangeAll, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumAllM, enumPredM, enumCondE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE]
  generalize hB : Expr.seq _ _ = B
  generalize hxs : rangeVals lo up x = xs at hq ⊢
  have hlen : xs.length < c.fuel := by rw [← hxs]; simpa using hfuel
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.range lo up x)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.bool ((rangeVals lo up x).all (fun v => (q v).truthy))), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockGivenM_run, blockMarker]
    rw [sendBlock_range]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let p : Value → Bool := fun x => (q x).truthy
    let np : Value → Bool := fun x => !p x
    let E0 : Env := [("%r", Value.bool true), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.range lo up x)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool true) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (xs.take i).find? np = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool (xs.all p))
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hx, hy, hc', hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf hsh
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var, blockGivenM_run]
      by_cases hp : (q xs[i]).truthy = true
      · left
        simp only [hp, ite_true]
        simp [handleO, excO]
        have hnp : np xs[i] = false := by simp [np, p, hp]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, ?_, ?_, find?_take_succ_none hi hnf hnp⟩ <;>
          simp only [restoreVars, hx, hy, hc']
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_self]
      · right
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        have hall : xs.all p = false := all_false_of_mem hxi hp'
        simp only [hall, restoreVars, hx, hy, hc']
        rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_range_stops' (mode := c.mode) hxs I Q hstep hlen h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have hnone : xs.find? np = none := by simpa [List.take_of_length_le] using hnf
      have hall : xs.all p = true := all_of_find_not_none hnone
      simp only [p] at hall
      simp [bindO, hr, hall, hsh, hso, hsf, hxs]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, p, hxs]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

theorem builtinEnumTarget_rangeNone :
    builtinEnumTarget? "Range#none?&" = some (enumNoneM "Range", true) := by
  with_unfolding_all rfl

/-- **組み込みの Range の `none?`**: ブロックが状態を変えずに要素 `x` について `q x` を返すなら、`none?` は `q x` が真になる要素が
ないかを返し、状態を変えない。真になったところで `break` する。 -/
theorem range_none_call {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Range#none?&") (hc : c.blk = some ub) (hfuel : rangeLen lo up x < c.fuel)
    (hq : ∀ v ∈ rangeVals lo up x, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [v] s = (.ok (q v), s)) :
    table ms (k + 2) (blockName (methodKey "Range" "none?")) [.range lo up x] c st =
      (.ok (.bool (!(rangeVals lo up x).any (fun v => (q v).truthy))), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_rangeNone, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumNoneM, enumPredM, enumCondE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE]
  generalize hB : Expr.seq _ _ = B
  generalize hxs : rangeVals lo up x = xs at hq ⊢
  have hlen : xs.length < c.fuel := by rw [← hxs]; simpa using hfuel
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.range lo up x)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.bool (!(rangeVals lo up x).any (fun v => (q v).truthy))), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockGivenM_run, blockMarker]
    rw [sendBlock_range]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let p : Value → Bool := fun x => (q x).truthy
    let E0 : Env := [("%r", Value.bool true), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.range lo up x)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool true) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (xs.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool (!xs.any p))
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hx, hy, hc', hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf hsh
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var, blockGivenM_run]
      by_cases hp : (q xs[i]).truthy = true
      · right
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        have hany : xs.any p = true := List.any_eq_true.2 ⟨xs[i], hxi, hp⟩
        simp only [hany, Bool.not_true, restoreVars, hx, hy, hc']
        rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self]
      · left
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp only [restoreVars, hx, hy, hc']
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_self]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_range_stops' (mode := c.mode) hxs I Q hstep hlen h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hany : xs.any p = false := any_false_of_find_none hnone
      simp only [p] at hany
      simp [bindO, hr, hany, hsh, hso, hsf, hxs]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, p, hxs]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

theorem builtinEnumTarget_rangeFindIndex :
    builtinEnumTarget? "Range#find_index&" = some (enumFindIndexM "Range", true) := by
  with_unfolding_all rfl


/-- **組み込みの Range の `find_index`（ブロックつき）**: ブロックが状態を変えずに要素 `x` について `q x` を返すなら、`find_index` は
`q x` が真になる最初の要素の添字（なければ nil）を返し、状態を変えない。添字 `%i` を1ずつ足すので、Spinel のモードでは要素の数（`rangeLen lo up x`）が
`2^63 - 1` より小さいことを前提にする（CRuby のモードでは前提なし）。 -/
theorem range_find_index_call {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Range#find_index&") (hc : c.blk = some ub) (hfuel : rangeLen lo up x < c.fuel)
    (hmode : c.mode = .cruby ∨ rangeLen lo up x < 9223372036854775807)
    (hq : ∀ v ∈ rangeVals lo up x, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [v] s = (.ok (q v), s)) :
    table ms (k + 2) (blockName (methodKey "Range" "find_index")) [.range lo up x] c st =
      (.ok (idxVal ((rangeVals lo up x).findIdx? (fun v => (q v).truthy))), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hfits := fits_of_n (n := (rangeVals lo up x).length) (by simpa using hmode)
  have hf0 : Fits c.mode 0 := by have := hfits 0 (by omega); simpa using this
  have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_rangeFindIndex, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumFindIndexM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE]
  generalize hB : Expr.seq _ _ = B
  generalize hxs : rangeVals lo up x = xs at hq hfits ⊢
  have hlen : xs.length < c.fuel := by rw [← hxs]; simpa using hfuel
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.range lo up x)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (idxVal ((rangeVals lo up x).findIdx? (fun v => (q v).truthy))), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, enumI, denoteArgs_nil,
      blockGivenM_run, blockMarker, lit_run hf0]
    rw [sendBlock_range]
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
      ("%block", Value.bool true), ("self", Value.range lo up x)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_range_stops' (mode := c.mode) hxs I Q hstep hlen h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, -, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hidx : xs.findIdx? p = none := findIdx?_none_of_find_none hnone
      simp only [p] at hidx
      simp [bindO, hr, hidx, idxVal, hsh, hso, hsf, hxs]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, p, hxs]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

/-! ## Hash -/

theorem builtinEnumTarget_hashAll :
    builtinEnumTarget? "Hash#all?&" = some ({ enumAllM "Hash" with body := (enumAllM "Hash").body.assocEach }, true) := by
  with_unfolding_all rfl

/-- **組み込みの Hash の `all?`（ブロックつき）**: ブロックが組 `[k, v]` の配列について状態を変えずに `q k v` を返すなら、
`all?` は全部の組で `q k v` が真かを返す。偽になったところで `break` する。状態はヒープの末尾が伸びる（組の配列）だけ。 -/
theorem hash_all_call {ms : Methods} {k a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} {c : Ctx} {st : St} {ub : Blk}
    {q : Value → Value → Value}
    (hms : NoDef ms "Hash#all?&") (hc : c.blk = some ub) (ha : hashGet st.heap a = some (es, d, n)) (hfuel : es.length < c.fuel)
    (hq : ∀ kv ∈ es, ∀ b s, s.frames = st.frames → arrGet s.heap b = some [kv.1, kv.2] →
      ub [.ref "Array" b] s = (.ok (q kv.1 kv.2), s)) :
    ∃ ys, table ms (k + 2) (blockName (methodKey "Hash" "all?")) [.ref "Hash" a] c st =
      (.ok (.bool (es.all (fun kv => (q kv.1 kv.2).truthy))), { st with heap := st.heap ++ ys }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hA := heap_of_hashGet ha
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hA).1
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_hashAll, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumAllM, enumPredM, enumCondE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE,
    enumEachE, defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE, Expr.assocEach]
  generalize hB : Expr.seq _ _ = B
  let p : Value × Value → Bool := fun kv => (q kv.1 kv.2).truthy
  let H1 : Heap := st.heap.set a (.hash es d (n + 1))
  have hH1 : hashGet H1 a = some (es, d, n + 1) := by simp [H1, hashGet, hlt]
  have key : ∃ ys S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Hash" a)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.bool (es.all p)), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ ys ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockGivenM_run, blockMarker]
    rw [sendBlock_hash]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let E0 : Env := [("%r", Value.bool true), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.ref "Hash" a)]
    let I : Nat → St → Prop := fun i s => (∃ ys, s.heap = H1 ++ ys) ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool true) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (es.take i).find? (fun kv => !p kv) = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ (∃ ys, s.heap = H1 ++ ys) ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool (es.all p))
    have hstep : ∀ i (hi : i < es.length) s, I i s →
        (∃ v s', BK.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
          I (i + 1) s') ∨
        (∃ e s', BK.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
          Q e s') := by
      intro i hi s ⟨⟨ys, hsh⟩, hso, hsf, hr, hm, hx, hy, hc', hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "%x" (.ref "Array" s.heap.length)) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : es[i] ∈ es := List.getElem_mem hi
      have hq' : ∀ e, ub [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]], env := e } =
          (.ok (q es[i].1 es[i].2), { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]], env := e }) :=
        fun e => hq _ hxi _ _ hsf (arrGet_append_self _ _)
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var, blockGivenM_run]
      by_cases hp : (q es[i].1 es[i].2).truthy = true
      · left
        simp only [hp, ite_true]
        simp [handleO, excO]
        have hnp : (fun kv => !p kv) es[i] = false := by simp [p, hp]
        refine ⟨_, _, ⟨rfl, rfl⟩, ⟨ys ++ [.arr [es[i].1, es[i].2]], by simp [hsh]⟩, hso, hsf, ?_, ?_, ?_, ?_, ?_,
          find?_take_succ_none hi hnf hnp⟩ <;>
          simp only [restoreVars, hx, hy, hc']
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_self]
      · right
        have hp' : (q es[i].1 es[i].2).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, ⟨ys ++ [.arr [es[i].1, es[i].2]], by simp [hsh]⟩, hso, hsf, ?_⟩
        have hall : es.all p = false := all_false_of_mem hxi hp'
        simp only [hall, restoreVars, hx, hy, hc']
        rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self]
    have hS0 : hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap, frames := st.frames } =
        { env := E0, out := st.out, heap := H1, frames := st.frames } := by
      rw [hashIterSet_heap (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) hA]
    have h0 : I 0 (hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap, frames := st.frames }) := by
      rw [hS0]; exact ⟨⟨[], by simp⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    have hback : ∀ s' ys, s'.heap = H1 ++ ys → hashIterSet (· - 1) a s' = { s' with heap := st.heap ++ ys } := fun s' ys h =>
      hashIterSet_back_append (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) hA
        (by rw [hS0]; exact h)
    rcases each_assoc_stops (mode := c.mode) (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) I Q ha
      (fun i s hI => by obtain ⟨ys, hys⟩ := hI.1; rw [hys]; exact hashGet_append_left hH1) hstep hfuel h0 with
      ⟨s', h, ⟨ys, hsh⟩, hso, hsf, hr, -, -, -, -, hnf⟩ | ⟨e, s', h, rfl, ⟨ys, hsh⟩, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h, hback s' ys hsh]
      have hnone : es.find? (fun kv => !p kv) = none := by simpa [List.take_of_length_le] using hnf
      have hall : es.all p = true := all_of_find_not_none hnone
      refine ⟨ys, { s' with heap := st.heap ++ ys }, ?_, hso, rfl, hsf⟩
      simp [bindO, hr, hall]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h, hback s' ys hsh]
      refine ⟨ys, { s' with heap := st.heap ++ ys }, ?_, hso, rfl, hsf⟩
      simp [bindO, brkResult, hr]
  obtain ⟨ys, S, h1, h2, h3, h4⟩ := key
  refine ⟨ys, ?_⟩
  rw [h1]; cases st; cases S; simp_all [p]

theorem builtinEnumTarget_hashNone :
    builtinEnumTarget? "Hash#none?&" = some ({ enumNoneM "Hash" with body := (enumNoneM "Hash").body.assocEach }, true) := by
  with_unfolding_all rfl

/-- **組み込みの Hash の `none?`（ブロックつき）**: ブロックが組 `[k, v]` の配列について状態を変えずに `q k v` を返すなら、
`none?` は `q k v` が真になる組がないかを返す。状態はヒープの末尾が伸びる（組の配列）だけ。 -/
theorem hash_none_call {ms : Methods} {k a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} {c : Ctx} {st : St} {ub : Blk}
    {q : Value → Value → Value}
    (hms : NoDef ms "Hash#none?&") (hc : c.blk = some ub) (ha : hashGet st.heap a = some (es, d, n)) (hfuel : es.length < c.fuel)
    (hq : ∀ kv ∈ es, ∀ b s, s.frames = st.frames → arrGet s.heap b = some [kv.1, kv.2] →
      ub [.ref "Array" b] s = (.ok (q kv.1 kv.2), s)) :
    ∃ ys, table ms (k + 2) (blockName (methodKey "Hash" "none?")) [.ref "Hash" a] c st =
      (.ok (.bool (!es.any (fun kv => (q kv.1 kv.2).truthy))), { st with heap := st.heap ++ ys }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hA := heap_of_hashGet ha
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hA).1
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_hashNone, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumNoneM, enumPredM, enumCondE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE,
    enumEachE, defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE, Expr.assocEach]
  generalize hB : Expr.seq _ _ = B
  let p : Value × Value → Bool := fun kv => (q kv.1 kv.2).truthy
  let H1 : Heap := st.heap.set a (.hash es d (n + 1))
  have hH1 : hashGet H1 a = some (es, d, n + 1) := by simp [H1, hashGet, hlt]
  have key : ∃ ys S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Hash" a)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.bool (!es.any p)), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ ys ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockGivenM_run, blockMarker]
    rw [sendBlock_hash]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let E0 : Env := [("%r", Value.bool true), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.ref "Hash" a)]
    let I : Nat → St → Prop := fun i s => (∃ ys, s.heap = H1 ++ ys) ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool true) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (es.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ (∃ ys, s.heap = H1 ++ ys) ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool (!es.any p))
    have hstep : ∀ i (hi : i < es.length) s, I i s →
        (∃ v s', BK.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
          I (i + 1) s') ∨
        (∃ e s', BK.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
          Q e s') := by
      intro i hi s ⟨⟨ys, hsh⟩, hso, hsf, hr, hm, hx, hy, hc', hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "%x" (.ref "Array" s.heap.length)) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : es[i] ∈ es := List.getElem_mem hi
      have hq' : ∀ e, ub [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]], env := e } =
          (.ok (q es[i].1 es[i].2), { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]], env := e }) :=
        fun e => hq _ hxi _ _ hsf (arrGet_append_self _ _)
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var, blockGivenM_run]
      by_cases hp : (q es[i].1 es[i].2).truthy = true
      · right
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, ⟨ys ++ [.arr [es[i].1, es[i].2]], by simp [hsh]⟩, hso, hsf, ?_⟩
        have hany : es.any p = true := List.any_eq_true.2 ⟨es[i], hxi, hp⟩
        simp only [hany, Bool.not_true, restoreVars, hx, hy, hc']
        rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self]
      · left
        have hp' : (q es[i].1 es[i].2).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, ⟨ys ++ [.arr [es[i].1, es[i].2]], by simp [hsh]⟩, hso, hsf, ?_, ?_, ?_, ?_, ?_,
          find?_take_succ_none (p := p) hi hnf hp'⟩ <;>
          simp only [restoreVars, hx, hy, hc']
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_self]
    have hS0 : hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap, frames := st.frames } =
        { env := E0, out := st.out, heap := H1, frames := st.frames } := by
      rw [hashIterSet_heap (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) hA]
    have h0 : I 0 (hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap, frames := st.frames }) := by
      rw [hS0]; exact ⟨⟨[], by simp⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    have hback : ∀ s' ys, s'.heap = H1 ++ ys → hashIterSet (· - 1) a s' = { s' with heap := st.heap ++ ys } := fun s' ys h =>
      hashIterSet_back_append (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) hA
        (by rw [hS0]; exact h)
    rcases each_assoc_stops (mode := c.mode) (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) I Q ha
      (fun i s hI => by obtain ⟨ys, hys⟩ := hI.1; rw [hys]; exact hashGet_append_left hH1) hstep hfuel h0 with
      ⟨s', h, ⟨ys, hsh⟩, hso, hsf, hr, -, -, -, -, hnf⟩ | ⟨e, s', h, rfl, ⟨ys, hsh⟩, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h, hback s' ys hsh]
      have hnone : es.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hany : es.any p = false := by
        rw [List.any_eq_false]; intro x hx; have := List.find?_eq_none.1 hnone x hx; simpa using this
      refine ⟨ys, { s' with heap := st.heap ++ ys }, ?_, hso, rfl, hsf⟩
      simp [bindO, hr, hany]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h, hback s' ys hsh]
      refine ⟨ys, { s' with heap := st.heap ++ ys }, ?_, hso, rfl, hsf⟩
      simp [bindO, brkResult, hr]
  obtain ⟨ys, S, h1, h2, h3, h4⟩ := key
  refine ⟨ys, ?_⟩
  rw [h1]; cases st; cases S; simp_all [p]

theorem builtinEnumTarget_hashFindIndex :
    builtinEnumTarget? "Hash#find_index&" = some ({ enumFindIndexM "Hash" with body := (enumFindIndexM "Hash").body.assocEach }, true) := by
  with_unfolding_all rfl

/-- **組み込みの Hash の `find_index`（ブロックつき）**: ブロックが組 `[k, v]` の配列について状態を変えずに `q k v` を返すなら、
`find_index` は `q k v` が真になる最初の組の添字（なければ nil）を返す。Spinel のモードでは組の数が `2^63 - 1` より小さいことを前提にする。状態はヒープの末尾が伸びる（組の配列）だけ。 -/
theorem hash_find_index_call {ms : Methods} {k a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} {c : Ctx} {st : St} {ub : Blk}
    {q : Value → Value → Value}
    (hms : NoDef ms "Hash#find_index&") (hc : c.blk = some ub) (ha : hashGet st.heap a = some (es, d, n)) (hfuel : es.length < c.fuel)
    (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807)
    (hq : ∀ kv ∈ es, ∀ b s, s.frames = st.frames → arrGet s.heap b = some [kv.1, kv.2] →
      ub [.ref "Array" b] s = (.ok (q kv.1 kv.2), s)) :
    ∃ ys, table ms (k + 2) (blockName (methodKey "Hash" "find_index")) [.ref "Hash" a] c st =
      (.ok (idxVal (es.findIdx? (fun kv => (q kv.1 kv.2).truthy))), { st with heap := st.heap ++ ys }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hfits := fits_of_n hmode
  have hf0 : Fits c.mode 0 := by have := hfits 0 (by omega); simpa using this
  have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  have hA := heap_of_hashGet ha
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hA).1
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_hashFindIndex, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumFindIndexM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE,
    enumEachE, defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE, Expr.assocEach]
  generalize hB : Expr.seq _ _ = B
  let p : Value × Value → Bool := fun kv => (q kv.1 kv.2).truthy
  let H1 : Heap := st.heap.set a (.hash es d (n + 1))
  have hH1 : hashGet H1 a = some (es, d, n + 1) := by simp [H1, hashGet, hlt]
  have key : ∃ ys S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Hash" a)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (idxVal (es.findIdx? p)), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ ys ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, enumI, denoteArgs_nil,
      blockGivenM_run, blockMarker, lit_run hf0]
    rw [sendBlock_hash]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let E0 : Env := [("%r", Value.nil), ("%i", Value.int 0), ("%a", Value.nil), ("%u", Value.bool true),
      ("%block", Value.bool true), ("self", Value.ref "Hash" a)]
    let I : Nat → St → Prop := fun i s => (∃ ys, s.heap = H1 ++ ys) ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some .nil ∧ List.lookup "%i" s.env = some (.int i) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (es.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ (∃ ys, s.heap = H1 ++ ys) ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (idxVal (es.findIdx? p))
    have hstep : ∀ i (hi : i < es.length) s, I i s →
        (∃ v s', BK.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
          I (i + 1) s') ∨
        (∃ e s', BK.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
          Q e s') := by
      intro i hi s ⟨⟨ys, hsh⟩, hso, hsf, hr, hI, hm, hx, hy, hc', hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "%x" (.ref "Array" s.heap.length)) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hI1 : List.lookup "%i" (s.env.set "%x" (.ref "Array" s.heap.length)) = some (.int i) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hI
      have hxi : es[i] ∈ es := List.getElem_mem hi
      have hfi : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
      have hq' : ∀ e, ub [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]], env := e } =
          (.ok (q es[i].1 es[i].2), { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]], env := e }) :=
        fun e => hq _ hxi _ _ hsf (arrGet_append_self _ _)
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        enumR, enumI, Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self, hI1, binop, binopO,
        lit_run hf1, evalBinOp_add hfi]
      by_cases hp : (q es[i].1 es[i].2).truthy = true
      · right
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, ⟨ys ++ [.arr [es[i].1, es[i].2]], by simp [hsh]⟩, hso, hsf, ?_⟩
        simp only [findIdx?_of_take_none (p := p) hi hnf hp, idxVal, Option.map_some, Option.getD_some, restoreVars, hx, hy, hc']
        simp only [lookup_filter_ite, lookup_set_ite]; simp
      · left
        have hp' : (q es[i].1 es[i].2).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, ⟨ys ++ [.arr [es[i].1, es[i].2]], by simp [hsh]⟩, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_,
          find?_take_succ_none (p := p) hi hnf hp'⟩ <;>
          simp only [restoreVars, hx, hy, hc'] <;>
          simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hr, hm, blockMarker] <;> simp [blockMarker] at hm <;> exact hm
    have hS0 : hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap, frames := st.frames } =
        { env := E0, out := st.out, heap := H1, frames := st.frames } := by
      rw [hashIterSet_heap (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) hA]
    have h0 : I 0 (hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap, frames := st.frames }) := by
      rw [hS0]; exact ⟨⟨[], by simp⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    have hback : ∀ s' ys, s'.heap = H1 ++ ys → hashIterSet (· - 1) a s' = { s' with heap := st.heap ++ ys } := fun s' ys h =>
      hashIterSet_back_append (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) hA
        (by rw [hS0]; exact h)
    rcases each_assoc_stops (mode := c.mode) (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) I Q ha
      (fun i s hI => by obtain ⟨ys, hys⟩ := hI.1; rw [hys]; exact hashGet_append_left hH1) hstep hfuel h0 with
      ⟨s', h, ⟨ys, hsh⟩, hso, hsf, hr, -, -, -, -, -, hnf⟩ | ⟨e, s', h, rfl, ⟨ys, hsh⟩, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h, hback s' ys hsh]
      have hnone : es.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hidx : es.findIdx? p = none := findIdx?_none_of_find_none hnone
      refine ⟨ys, { s' with heap := st.heap ++ ys }, ?_, hso, rfl, hsf⟩
      simp [bindO, hr, hidx, idxVal]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h, hback s' ys hsh]
      refine ⟨ys, { s' with heap := st.heap ++ ys }, ?_, hso, rfl, hsf⟩
      simp [bindO, brkResult, hr]
  obtain ⟨ys, S, h1, h2, h3, h4⟩ := key
  refine ⟨ys, ?_⟩
  rw [h1]; cases st; cases S; simp_all [p]

end SpinelSem
