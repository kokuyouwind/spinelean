import SpinelSem.BuiltinEnumLemmas
import SpinelSem.EnumPeekLemmas

/-!
# 段階54: 組み込みの Array の `find`・`any?`（ブロックつき）の一般の仕様

docs/decisions/2026-12-03-enumerator-int-str.md。段階45・46 の `enum_find_call`・`enum_any_call` は、`include Enumerable` した
クラス（`each` を Ruby で書いたもの。高階の仕様 `EachStops`）の形だった。組み込みの Array の `find`・`any?` も Enumerable の本体
（`builtinEnumTable` の `Array#find`・`Array#any?`）が動かすが、その中の `self.each { ... }` は組み込みの `Array#each`（`blockSendO`）に
なるので、段階50 の途中で止まる `each_arr_stops` を使って同じ形の仕様を示す。

- `arr_find_call`: ブロックが状態を変えずに要素 `x` について `q x` を返すなら、`find` は `q x` が真になる最初の要素（なければ nil）を返し、
  状態を変えない。見つけたところで `break` するので、それより後の要素ではブロックは動かない
- `arr_any_call`: 同じ前提で、`any?` は `q x` が真になる要素があるかを返す
- ブロックの前提は、メソッドを呼んだ時点の積んだ変数（`frames`）とヒープの状態についてだけでよい（`yield` で呼ぶブロックは積んだ変数を読む）
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

theorem builtinEnumTarget_arrFind :
    builtinEnumTarget? "Array#find&" = some (enumFindM "Array" "find", true) := by
  with_unfolding_all rfl

theorem arr_find_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#find&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "find")) [.ref "Array" b] c st =
      (.ok ((xs.find? (fun x => (q x).truthy)).getD .nil), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_arrFind, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumFindM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } = (.ok ((xs.find? (fun x => (q x).truthy)).getD .nil), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockGivenM_run, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let p : Value → Bool := fun x => (q x).truthy
    let ans : Value := (xs.find? p).getD .nil
    let E0 : Env := [("%r", Value.nil), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some .nil ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (xs.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some ans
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
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var]
      by_cases hp : (q xs[i]).truthy = true
      · right
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        simp only [ans, p, find?_of_take_none hi hnf hp, restoreVars, hx, hy, hc', Option.getD_some]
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
      simp only [p] at hnone
      simp [bindO, hr, hnone, hsh, hso, hsf]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, ans, p]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

theorem builtinEnumTarget_arrAny :
    builtinEnumTarget? "Array#any?&" = some (enumAnyM "Array", true) := by
  with_unfolding_all rfl

theorem arr_any_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#any?&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "any?")) [.ref "Array" b] c st =
      (.ok (.bool (xs.any (fun x => (q x).truthy))), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_arrAny, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumAnyM, enumPredM, enumCondE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.bool (xs.any (fun x => (q x).truthy))), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockGivenM_run, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let p : Value → Bool := fun x => (q x).truthy
    let ans : Value := .bool (xs.any p)
    let E0 : Env := [("%r", Value.bool false), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool false) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (xs.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some ans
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
        simp only [ans, hany, restoreVars, hx, hy, hc']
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
      have hany : xs.any p = false := by
        rw [List.any_eq_false]; intro x hx; have := List.find?_eq_none.1 hnone x hx; simpa using this
      simp only [p] at hany
      simp [bindO, hr, hany, hsh, hso, hsf]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, ans, p]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

/-- 名前 `x` のない環境から `x` を除いても変わらない。 -/
theorem filter_ne_of_lookup_none {E : Env} {x : String} (h : List.lookup x E = none) : E.filter (·.1 != x) = E := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    obtain ⟨y, v⟩ := p
    by_cases hxy : x = y
    · subst hxy; simp [List.lookup] at h
    · have hb : (x == y) = false := by simpa using hxy
      have h' : List.lookup x E = none := by simpa [List.lookup, hb] using h
      have hyx : (y != x) = true := by simpa using Ne.symm hxy
      simp [List.filter, hyx, ih h']

/-- ブロックの中だけの変数 `x` に値を入れてから戻すと、`x` のなかった環境に戻る。 -/
theorem restore_set_of_none {E : Env} {x : String} {v : Value} (h : List.lookup x E = none) :
    restoreVars E [x] (E.set x v) = E := by
  simp only [restoreVars, h, Env.set, List.filter_cons, bne_self_eq_false]
  simp [List.filter_filter, filter_ne_of_lookup_none h]
