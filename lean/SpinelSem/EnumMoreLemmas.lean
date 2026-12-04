import SpinelSem.EnumerableLemmas

/-!
# 段階45: 残りの Enumerable の仕様の証明の補題

docs/decisions/2026-12-02-enum-more.md。段階44 の `EachYields` は、ブロックがいつも正常に戻る形だけを扱っていた。
`find`・`include?`・`first`・`any?` などは、答えが決まったところで `break` して `each` を止める（CRuby の `rb_iter_break`）。
ここでは、ブロックが失敗で終わる場合も含めた `each` の高階の仕様 `EachStops` を足し、

- `eachYields_of_eachStops`: `EachStops` から `EachYields` が出る（段階44 の補題もそのまま使える）
- `enum_find_call`: `find` は、ブロックの値が真になった最初の要素（なければ nil）を返し、状態を変えない

を示す。`each` の `EachStops` はクラスごとに示す（例: `Specs/ScoreCard.lean` の `each_stops`）。
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-- **途中で止まりうる `each` の高階の仕様**（段階45）: `EachYields`（段階44）に、ブロックが失敗（`break` など）で終わる場合を足したもの。
ブロック `y` が `i` 回目の要素で呼ばれるたびに、不変条件 `J i` を `J (i + 1)` に進めて正常に戻るか、`return` でない失敗 `e` で
状態 `s'` について `Q e s'` を満たして終わるなら、`each` は `J xs.length` で正常に終わるか、ある失敗 `e` で `Q e` を満たして終わる。
`J` はローカル変数によらない性質。`each` が失敗をそのまま伝える（`rescue`・`ensure` で受けない）ことを表す。 -/
def EachStops (ms : Methods) (k : Nat) (C : String) (v : Value) (xs : List Value) (c : Ctx) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop),
    (∀ i s (e : Env), J i s → J i { s with env := e }) → J 0 st →
    (∀ i (hi : i < xs.length) s, J i s → s.heap = st.heap →
      (∃ v' s', y [xs[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.heap = s.heap ∧ J (i + 1) s') ∨
      (∃ e s', y [xs[i]] s = (.error e, s') ∧ (∀ w, e ≠ .ret w) ∧ Q e s')) →
    ∃ r s', table ms (k + 1) (blockName (methodKey C "each")) [v] { c with blk := some y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ s'.heap = st.heap ∧ J xs.length s') ∨ (∃ e, r = .error e ∧ Q e s'))

/-- 途中で止まりうる `each` は、止まらないブロックについて `EachYields` を満たす。 -/
theorem eachYields_of_eachStops {ms : Methods} {k : Nat} {C : String} {v : Value} {xs : List Value} {c : Ctx}
    (h : EachStops ms k C v xs c) : EachYields ms k C v xs c := by
  intro y st J hJ h0 hy
  obtain ⟨r, s', hcall, hcase⟩ := h y st J (fun _ _ => False) hJ h0 (fun i hi s hs hh => .inl (hy i hi s hs hh))
  rcases hcase with ⟨v', rfl, hse, hsh, hJ'⟩ | ⟨e, -, hf⟩
  · exact ⟨v', s', hcall, hse, hsh, hJ'⟩
  · exact hf.elim

theorem find?_of_take_none {xs : List α} {p : α → Bool} {i : Nat} (hi : i < xs.length)
    (hn : (xs.take i).find? p = none) (hp : p xs[i] = true) : xs.find? p = some xs[i] := by
  have h := List.take_append_drop i xs
  have hd := List.drop_eq_getElem_cons hi
  calc xs.find? p = (xs.take i ++ xs.drop i).find? p := by rw [h]
    _ = some xs[i] := by rw [List.find?_append, hn, Option.none_or, hd, List.find?_cons, hp]

theorem find?_take_succ_none {xs : List α} {p : α → Bool} {i : Nat} (hi : i < xs.length)
    (hn : (xs.take i).find? p = none) (hp : p xs[i] = false) : (xs.take (i + 1)).find? p = none := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.find?_append, hn]
  simp [hp]

/-- **`find` の一般の仕様**（Enumerable#find・detect、ブロックつき・引数なし）: `each` が値 `xs` を順に渡し（途中で止まりうる形
`EachStops`）、ユーザーのブロックが状態を変えずに要素 `x` について `q x` を返すなら、`find` はブロックの値が真になった最初の要素
（なければ nil）を返し、状態を変えない。見つけたところで `break` して `each` を止めるので、それより後の要素ではブロックも `each` の
続きも動かない（CRuby の `find_i` の `rb_iter_break`）。 -/
theorem enum_find_call {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs : List Value} {c : Ctx}
    {st : St} {ub : Blk} {q : Value → Value}
    (hn : ms.find? (blockName (methodKey C "find")) = none)
    (ht : blockTarget? ms (blockName (methodKey C "find")) = some (methodKey C "find"))
    (hf : ms.find? (methodKey C "find") = some (enumFindM C "find"))
    (hc : c.blk = some ub)
    (he : EachStops ms k C (.obj C fs) xs c)
    (hq : ∀ x ∈ xs, ∀ s, ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey C "find")) [.obj C fs] c st =
      (.ok ((xs.find? (fun x => (q x).truthy)).getD .nil), st) := by
  rw [table_succ]
  simp only [invokeO, invokeDefO, hn, ht, invokeBlockO, hf]
  simp [enumFindM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.obj C fs)], out := st.out, heap := st.heap, frames := st.frames } = (.ok ((xs.find? (fun x => (q x).truthy)).getD .nil), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockGivenM_run, blockMarker]
    rw [sendBlock_obj _ _ _ (by decide)]
    generalize hY : yieldBlkO _ _ _ = Y
    let p : Value → Bool := fun x => (q x).truthy
    let ans : Value := (xs.find? p).getD .nil
    let E0 : Env := [("%r", Value.nil), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.obj C fs)]
    let J : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "%r" E = some .nil ∧ List.lookup blockMarker E = some (.bool true) ∧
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
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq _ hxi]
      by_cases hp : (q xs[i]).truthy = true
      · right
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp
        refine ⟨_, _, ⟨rfl, rfl⟩, fun w h => Error.noConfusion h, rfl, hsh, hso, _, rfl, ?_⟩
        simp only [ans, find?_of_take_none hi hnf hp, restoreVars, hx, hy, hc', Option.getD_some]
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
      simp only [ans, p] at hnone
      simp [hr, hnone, hsh, hso]
    · simp only [E0] at hcall
      simp [callBlockO, hcall, he1, popFrameO, hsf, hr, hsh, hso]
      exact ⟨_, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all
end SpinelSem
