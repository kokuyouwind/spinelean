import SpinelSem.NanSearchLemmas
import SpinelSem.PredIndexLemmas

/-!
# 値を渡す `find_index(obj)` の一般の仕様

docs/decisions/2026-12-03-each-with-index-enumerator.md。Enumerable#find_index は、ブロックの代わりに値 `obj` を渡すと、
`x == obj` が真になる最初の要素の添字を返す（CRuby の `find_index_i`、`rb_equal`。意味論の本体は `enumFindIndexM` の2つ目の枝で、
`x == obj` を `Expr.opCall .eq`（Comparable などの `==` も呼ぶ二項演算）で比べる）。

- `arr_find_index_val_call`: 組み込みの Array の `find_index(obj)`。各要素 `x` について `x == obj` が状態を変えずに `q x` を返すなら、
  `q x` が真になる最初の添字（なければ nil）を返し、状態を変えない
- `arr_find_index_int_call`: Integer の配列と Integer の `obj` なら、`xs.findIdx? (· = obj)`（等しい最初の添字）
-/

namespace SpinelSem


theorem builtinEnumTarget_arrFindIndexNB :
    builtinEnumTarget? "Array#find_index" = some (enumFindIndexM "Array", false) := by
  kernel_rfl

/-- **組み込みの Array の `find_index(obj)`（値を渡す形、ブロックなし）**: 各要素 `x` について、`x == obj` の比べ方（`binopM`）が
状態を変えずに `q x` を返すなら、`find_index(obj)` は `q x` が真になる最初の要素の添字（なければ nil）を返し、状態を変えない。
`v` が NaN なら、`xs` に NaN がないことを前提にする（CRuby は同じ NaN のオブジェクトを等しいとするが、同じかどうかは意味論にない）。
添字 `%i` を1ずつ足すので、Spinel のモードでは要素の数が `2^63 - 1` より小さいことを前提にする。 -/
theorem arr_find_index_val_call {ms : Methods} {k b : Nat} {xs : List Value} {v : Value} {c : Ctx} {st : St} {q : Value → Value}
    (hms : NoDef ms "Array#find_index") (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hnan : isNaNKey v = true → ∀ x ∈ xs, isNaNKey x = false)
    (hq : ∀ x ∈ xs, ∀ (call : Callee) (c' : Ctx) s, c'.mode = c.mode → binopM call .eq x v c' s = (.ok (q x), s)) :
    table ms (k + 2) (methodKey "Array" "find_index") [.ref "Array" b, v] c st =
      (.ok (idxVal (xs.findIdx? (fun x => (q x).truthy))), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hfits := fits_of_n hmode
  have hf0 : Fits c.mode 0 := by have := hfits 0 (by omega); simpa using this
  have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrFindIndexNB, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [enumFindIndexM, enumFindIndexE, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE,
    Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(selfKey, Value.ref "Array" b), (cmpA, v)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (idxVal (xs.findIdx? (fun x => (q x).truthy))), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, enumI, denoteArgs_nil,
      blockGivenM_run, blockMarker, lit_run hf0]
    rw [denote_nanSearch rfl rfl, nanSearchHit_array ha hnan]
    simp [List.lookup]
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
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar,     
        var, env_lookup_eq, lookup_set_self, hI1, hA1, hq', binop, binopO, lit_run hf1, evalBinOp_add hfi]
      by_cases hp : (q xs[i]).truthy = true
      · right
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        simp only [findIdx?_of_take_none hi hnf hp, idxVal, restoreVars, hx, hy, hc']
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

/-- **Integer の配列の `find_index(n)`**: Integer の配列 `xs` と Integer `n` なら、`find_index(n)` は `n` と等しい最初の要素の添字
（なければ nil）を返し、状態を変えない。 -/
theorem arr_find_index_int_call {ms : Methods} {k b : Nat} {xs : List Int} {n : Int} {c : Ctx} {st : St}
    (hms : NoDef ms "Array#find_index") (ha : arrGet st.heap b = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807) :
    table ms (k + 2) (methodKey "Array" "find_index") [.ref "Array" b, .int n] c st =
      (.ok (idxVal (xs.findIdx? (fun x => decide (x = n)))), st) := by
  let q : Value → Value := fun x => match x with
    | .int a => .bool (decide (a = n))
    | _ => .nil
  have h := arr_find_index_val_call (k := k) (v := .int n) (q := q) hms ha (by simpa using hfuel) (by simpa using hmode) nofun (by
    intro x hx call c' s hc
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    rw [binopM_int _ _ _ _ (by intro d y h; cases h)]
    simp [binop, binopO, hc, evalBinOp_eq, liftE, q])
  rw [h, List.findIdx?_map]
  have hf : ((fun x => (q x).truthy) ∘ Value.int) = (fun x : Int => decide (x = n)) := by
    funext x; by_cases hx : x = n <;> simp [q, Value.truthy, hx]
  rw [hf]

end SpinelSem
