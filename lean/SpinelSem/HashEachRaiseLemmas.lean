import SpinelSem.HashLemmas
import SpinelSem.ReturnLemmas

/-!
# Hash の `each` の途中のブロックが例外で止まる補題

`h.each { |k, v| ... }` の `j` 回目のブロックが例外（`break` でないもの）で止まると、繰り返しも同じ例外で止まり、Hash の `each` の数は
元に戻る（`hashIterO` は例外で抜けても1つ減らす）。docs/decisions/2026-12-18-observer-recruit.md の Observable の仕様
（通知の途中で新しい観測する側を足すと RuntimeError で抜ける）に使う。

- `blockLoop_hash_err`・`each_hash_err`: `j` 回目まで不変条件 `I` を保ち、`j` 回目のブロックが例外で止まる繰り返し
- `table_call_rest_error`・`table_call_opt_error`: 可変長引数・既定引数のメソッドの本体が例外で止まる呼び出し（`table_call_error` の版）
-/

namespace SpinelSem

/-- `h.each { |k, v| ... }` の繰り返しで、`j` 回目より前の各回が組を変えずに `I` を保ち、`j` 回目のブロックが例外 `e` で止まるなら、
繰り返しも `e` で止まる。止まった状態は `j` 回目のブロックが止まった状態。 -/
theorem blockLoop_hash_err {blk : List Value → St → Outcome Value} {a : Nat} {es : List (Value × Value)} {d : Value} {m : Nat}
    {j : Nat} {e : Error} {P : St → Prop}
    (I : Nat → St → Prop) (hh : ∀ i s, i ≤ j → I i s → hashGet s.heap a = some (es, d, m)) (hj : j < es.length)
    (hstep : ∀ i (hi : i < j) s, I i s → ∃ v s', blk [(es[i]'(Nat.lt_trans hi hj)).1, (es[i]'(Nat.lt_trans hi hj)).2] s = (.ok v, s') ∧ I (i + 1) s')
    (herr : ∀ s, I j s → ∃ s', blk [es[j].1, es[j].2] s = (.error e, s') ∧ P s') :
    ∀ n i s, j - i < n → i ≤ j → I i s →
      ∃ s', blockLoop (hashSkipW es a (hashEntryBlk blk a)) (timesNext es.length) i n s = (.error e, s') ∧ P s' := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    have hb := hh i s hi hI
    have hlt : i < es.length := by omega
    have he : hashEntry? a [.int i] s = some es[i] := by
      simp [hashEntry?, hb, List.getElem?_eq_getElem hlt]
    by_cases hij : i < j
    · obtain ⟨v, s1, h1, hI1⟩ := hstep i hij s hI
      obtain ⟨s2, h2, hP⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
      refine ⟨s2, ?_, hP⟩
      have hx : hashSkipW es a (hashEntryBlk blk a) [.int i] s = (.ok v, s1) := by
        rw [hashSkipW_same hb]; simp only [hashEntryBlk, he]; exact h1
      simp [blockLoop, timesNext, hlt, hx, h2]
    · have hij' : i = j := by omega
      subst hij'
      obtain ⟨s1, h1, hP⟩ := herr s hI
      refine ⟨s1, ?_, hP⟩
      have hx : hashSkipW es a (hashEntryBlk blk a) [.int i] s = (.error e, s1) := by
        rw [hashSkipW_same hb]; simp only [hashEntryBlk, he]; exact h1
      simp [blockLoop, timesNext, hlt, hx]

/-- **`each` の途中で例外**: 始める前に `each` の数を1つ増やした状態で `I 0` が成り立ち、`j` 回目より前の各回が組を変えずに `I` を
保ち、`j` 回目のブロックが `break` でない例外 `e` で止まるなら、`h.each { ... }` も `e` で止まり、止まった状態の `each` の数を
1つ減らしたものが結果の状態。 -/
theorem each_hash_err {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Nat} {es : List (Value × Value)}
    {d : Value} {m : Nat} {bound : Nat} {st : St} {j : Nat} {e : Error} {P : St → Prop}
    (I : Nat → St → Prop) (h0 : hashGet st.heap a = some (es, d, m))
    (hh : ∀ i s, i ≤ j → I i s → hashGet s.heap a = some (es, d, m + 1)) (hj : j < es.length)
    (hstep : ∀ i (hi : i < j) s, I i s → ∃ v s', blk [(es[i]'(Nat.lt_trans hi hj)).1, (es[i]'(Nat.lt_trans hi hj)).2] s = (.ok v, s') ∧ I (i + 1) s')
    (herr : ∀ s, I j s → ∃ s', blk [es[j].1, es[j].2] s = (.error e, s') ∧ P s')
    (hnb : ∀ v, e ≠ .brk v) (hbound : es.length < bound) (hI0 : I 0 (hashIterSet (· + 1) a st)) :
    ∃ s', blockSendO mode blk bound (.ref "Hash" a) "each" [] st = (.error e, hashIterSet (· - 1) a s') ∧ P s' := by
  obtain ⟨s', h, hP⟩ := blockLoop_hash_err I hh hj hstep herr bound 0 _ (by omega) (by omega) hI0
  refine ⟨s', ?_, hP⟩
  cases e with
  | brk v => exact absurd rfl (hnb v)
  | _ => simp [blockSendO, hashEachO, hashIterO, h0, h, catchBrkO]

/-- 可変長引数のメソッドの本体が `return` でない例外 `e` で止まるなら、呼び出しも `e` で止まる（`table_call_error` の可変長引数の版）。 -/
theorem table_call_rest_error {ms : Methods} {k : Nat} {f r : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st st2 : St} {e : Error} (hf : ms.find? f = some m) (hrs : m.rest = some r) (hl : m.params.length ≤ vs.length)
    (hb : denote (table ms k) m.body c
      { st with heap := (st.heap ++ [.arr (vs.drop m.params.length)])
                env := ((m.params ++ [r]).zip (vs.take m.params.length ++ [.ref "Array" st.heap.length])) } = (.error e, st2))
    (he : ∀ v, e ≠ .ret v := by intro _ h; cases h)
    (hp : m.body.hasProcRet = false := by no_proc_ret) :
    table ms (k + 1) f vs c st = (.error e, excFix (fun s => { s with env := st.env, frames := st.frames }) e st2) := by
  rw [table_succ]
  have hl' : (m.params ++ [r]).length = (vs.take m.params.length ++ [Value.ref "Array" st.heap.length]).length := by
    simp [Nat.min_eq_left hl]
  cases e <;> simp_all [invokeO, invokeDefO, invokeDefN, MethodDef.restDef, withHomeO, catchRetO]

/-- 既定引数を省いた呼び出しで、本体（`m.withDefaults`）が `return` でない例外 `e` で止まるなら、呼び出しも `e` で止まる。 -/
theorem table_call_opt_error {ms : Methods} {k : Nat} {f : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st st2 : St} {e : Error} (hf : ms.find? f = some m) (hl : m.params.length ≠ vs.length) (ho : m.optOk vs.length = true)
    (hb : denote (table ms k) (m.withDefaults vs.length).body c { st with env := m.params.zip vs } = (.error e, st2))
    (hp : (m.withDefaults vs.length).body.hasProcRet = false) (he : ∀ v, e ≠ .ret v := by intro _ h; cases h)
    (hr : m.rest = none := by no_rest) :
    table ms (k + 1) f vs c st = (.error e, excFix (fun s => { s with env := st.env, frames := st.frames }) e st2) := by
  rw [table_succ]
  cases e <;> simp_all [invokeO, invokeDefO, withHomeO, catchRetO]

end SpinelSem
