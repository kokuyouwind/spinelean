import SpinelSem.EnumMoreLemmas

/-!
# 組み込みのクラスの Enumerable と、途中で止まるメソッドの一般の仕様

docs/decisions/2026-12-02-builtin-enum.md。`EachStops`（途中で止まりうる `each` の高階の仕様）から、
`find` と同じ形で `any?`（ブロックつき）・`first`（引数なし）・`include?` の一般の仕様を出す。
-/

namespace SpinelSem


theorem enum_any_call {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs : List Value} {c : Ctx}
    {st : St} {ub : Blk} {q : Value → Value}
    (hn : ms.find? (blockName (methodKey C "any?")) = none)
    (ht : blockTarget? ms (blockName (methodKey C "any?")) = some (methodKey C "any?"))
    (hf : ms.find? (methodKey C "any?") = some (enumAnyM C))
    (hc : c.blk = some ub)
    (he : EachStops ms k C (.obj C fs) xs c)
    (hq : ∀ x ∈ xs, ∀ s, ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey C "any?")) [.obj C fs] c st =
      (.ok (.bool (xs.any (fun x => (q x).truthy))), st) := by
  rw [table_succ]
  simp only [invokeO, hn, ht, invokeBlockO, hf]
  simp [enumAnyM, enumPredM, enumPatCallE, enumCondE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.obj C fs)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.bool (xs.any (fun x => (q x).truthy))), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockMarker]
    rw [sendBlock_obj _ _ _ (by decide)]
    generalize hY : yieldBlkO _ _ _ = Y
    let p : Value → Bool := fun x => (q x).truthy
    let ans : Value := .bool (xs.any p)
    let E0 : Env := [("%r", Value.bool false), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.obj C fs)]
    let J : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "%r" E = some (.bool false) ∧ List.lookup blockMarker E = some (.bool true) ∧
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
        simp only [ans, hany, restoreVars, hx, hy, hc']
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

/-- **`first` の一般の仕様**（Enumerable#first、引数なし・ブロックなし）: `each` が値 `xs` を順に渡す（途中で止まりうる形 `EachStops`）
なら、`first` は最初の要素（空なら nil）を返し、状態を変えない。最初の要素を受け取ったところで `break` して `each` を止めるので、
`each` の続きは動かない（CRuby の `first_i` の `rb_iter_break`）。 -/
theorem enum_first_call {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs : List Value} {c : Ctx}
    {st : St}
    (hf : ms.find? (methodKey C "first") = some (enumFirstM C "first"))
    (he : EachStops ms k C (.obj C fs) xs c) :
    table ms (k + 2) (methodKey C "first") [.obj C fs] c st = (.ok (xs.head?.getD .nil), st) := by
  rw [table_succ]
  simp only [invokeO, invokeDefO, hf]
  simp [enumFirstM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, argErrE, enumOptU, enumTakeE, numNotIntE, enumPushE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c ⟨[(selfKey, Value.obj C fs)], st.out, st.heap, st.frames⟩ =
      (.ok (xs.head?.getD .nil), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil]
    rw [sendBlock_obj _ _ _ (by decide)]
    generalize hY : yieldBlkO _ _ _ = Y
    let ans : Value := xs.head?.getD .nil
    let E0 : Env := [("%r", Value.nil), ("%a", Value.nil), ("%u", Value.bool true), ("self", Value.obj C fs)]
    let J : Nat → St → Prop := fun i s => i = 0 ∧ s.heap = st.heap ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "%r" E = some .nil ∧ List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧
      ∃ E, s.frames = E :: st.frames ∧ List.lookup "%r" E = some ans
    have hE := he Y { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames } J Q
      (fun i s e h => h) ⟨rfl, rfl, rfl, E0, rfl, rfl, rfl, rfl, rfl⟩ ?step
    case step =>
      intro i hi s ⟨hi0, hsh, hso, E, hsf, hr, hx, hy, hc'⟩ _
      subst hY hi0
      rw [yieldBlkO_cons hsf]
      simp [blockM, yieldArgs_one, bindParams, rubym, enumX, enumY, cmpVar, Env.lookup_set_self, breakM, RubyM.throw]
      refine ⟨_, _, ⟨rfl, rfl⟩, fun w h => Error.noConfusion h, rfl, hsh, hso, _, rfl, ?_⟩
      have hans : ans = xs[0] := by
        obtain ⟨y, ys, rfl⟩ : ∃ y ys, xs = y :: ys := by
          cases xs with
          | nil => exact absurd hi (by simp)
          | cons y ys => exact ⟨y, ys, rfl⟩
        rfl
      simp only [hans, restoreVars, hx, hy, hc']
      rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self]
    obtain ⟨r, s', hcall, hcase⟩ := hE
    have hcb : { c with blk := some Y } = ({ mode := c.mode, fuel := c.fuel, blk := some Y } : Ctx) := rfl
    rw [← hcb]
    rcases hcase with ⟨v', rfl, -, -, hlen, hsh, hso, E, hsf, hr, -, -, -⟩ | ⟨e, rfl, he1, hsh, hso, E, hsf, hr⟩
    · rw [callBlockO_ok hcall hsf]
      have hnil : xs = [] := List.length_eq_zero_iff.1 hlen
      subst hnil
      simp [hr, hsh, hso]
    · simp only [E0] at hcall
      simp [callBlockO, hcall, he1, popFrameO, hsf, hr, hsh, hso]
      exact ⟨_, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all


/-- **`include?` の一般の仕様**（Enumerable#include?・member?）: `each` が値 `xs` を順に渡し（途中で止まりうる形 `EachStops`）、
要素 `x` と `obj` の `x == obj` が状態を変えずに真偽 `eq x` になるなら、`include?(obj)` は `xs.any eq` を返し、状態を変えない。
見つけたところで `break` して `each` を止める（CRuby の `member_i` の `rb_iter_break`）。`==` は要素の側のメソッド（`rb_equal`）。`obj` は NaN でない
ことを前提にする（CRuby は同じ NaN のオブジェクトを等しいとするが、同じかどうかは意味論にない）。 -/
theorem enum_include_call {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs : List Value} {c : Ctx}
    {st : St} {obj : Value} {eq : Value → Bool}
    (hf : ms.find? (methodKey C "include?") = some (enumIncludeM C "include?"))
    (he : EachStops ms k C (.obj C fs) xs c) (hnan : isNaNKey obj = false)
    (hq : ∀ x ∈ xs, ∀ c' s, binopM (table ms (k + 1)) .eq x obj c' s = (.ok (.bool (eq x)), s)) :
    table ms (k + 2) (methodKey C "include?") [.obj C fs, obj] c st = (.ok (.bool (xs.any eq)), st) := by
  rw [table_succ]
  simp only [invokeO, invokeDefO, hf]
  simp [enumIncludeM, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE, Expr.hasProcRet, Expr.hasProcRetList]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c ⟨[(selfKey, Value.obj C fs), (cmpA, obj)], st.out, st.heap, st.frames⟩ =
      (.ok (.bool (xs.any eq)), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, denoteArgs_nil]
    rw [denote_nanSearch rfl rfl, nanSearchHit_of_not_nan hnan]
    simp [List.lookup]
    rw [sendBlock_obj _ _ _ (by decide)]
    generalize hY : yieldBlkO _ _ _ = Y
    let p : Value → Bool := eq
    let ans : Value := .bool (xs.any p)
    let E0 : Env := [("%r", Value.bool false), ("self", Value.obj C fs), ("%a", obj)]
    let J : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "%r" E = some (.bool false) ∧ List.lookup "%a" E = some obj ∧
      List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧ (xs.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧
      ∃ E, s.frames = E :: st.frames ∧ List.lookup "%r" E = some ans
    have hE := he Y { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames } J Q
      (fun i s e h => h) ⟨rfl, rfl, E0, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩ ?step
    case step =>
      intro i hi s ⟨hsh, hso, E, hsf, hr, ha, hx, hy, hc', hnf⟩ _
      subst hY
      rw [yieldBlkO_cons hsf]
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have ha1 : List.lookup "%a" (E.set "%x" xs[i]) = some obj := by
        rw [lookup_set_ne _ _ (by decide)]; exact ha
      have hEa : E.lookup "%a" = obj := by simp [Env.lookup, ha]
      simp [blockM, yieldArgs_one, bindParams, rubym, enumX, enumY, cmpVar, Env.lookup_set_self, 
        hEa, hq _ hxi]
      by_cases hp : eq xs[i] = true
      · simp only [hp, ite_true, breakM, RubyM.throw]
        simp
        refine ⟨_, _, ⟨rfl, rfl⟩, fun w h => Error.noConfusion h, rfl, hsh, hso, _, rfl, ?_⟩
        have hany : xs.any p = true := List.any_eq_true.2 ⟨xs[i], hxi, hp⟩
        simp only [ans, hany, restoreVars, hx, hy, hc']
        rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self]
      · have hp' : eq xs[i] = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, hsh, hso, _, rfl, ?_, ?_, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp only [restoreVars, hx, hy, hc']
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), ha]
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

end SpinelSem
