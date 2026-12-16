import SpinelSem.RangeLemmas
import SpinelSem.BlockCtlLemmas

namespace SpinelSem

/-!
# return を使う仕様の証明のための補題

docs/decisions/2026-12-01-return.md。

- `returnM v` は `.ret v` で止まる。止まった本体は、メソッドの呼び出し（`table`）が値 v の正常な戻りにする
  （`table_call_ret`・`table_call_ret_pure`）
- while の本体の `return` は、`whileM_of_inv'`（`next`・`break` 以外の失敗で止まる形）がそのまま使える
- `(a..b).each { ... }` のブロックの `return` は、`j` 回目で止まる形の繰り返しの補題（`each_range_stop`）
-/

@[simp] theorem handleO_ret (v : Value) (s : St) (k kb : Value → St → Outcome Value) :
    handleO (.error (.ret v), s) k kb = (.error (.ret v), s) := rfl

@[simp] theorem catchBrkO_ret (v : Value) (s : St) (k : α → St → Outcome Value) :
    catchBrkO (.error (.ret v), s) k = (.error (.ret v), s) := rfl

theorem returnM_run (v : Value) (c : Ctx) (st : St) : returnM v c st = (.error (.ret v), st) := rfl

theorem ret_ne_next (w : Value) : ∀ v, Error.ret w ≠ .next v := fun _ h => by cases h
theorem ret_ne_brk (w : Value) : ∀ v, Error.ret w ≠ .brk v := fun _ h => by cases h

/-- 本体が値 `v` で終わるか `return v` で止まり、出力とヒープを変えないなら（ローカル変数は書き換えてよい）、
呼び出しは状態を変えずに `v` を返す。 -/
theorem table_call_ret_pure {ms : Methods} {k : Nat} {f : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st : St} {v : Value} (hf : ms.find? f = some m) (hl : m.params.length = vs.length)
    (hb : ∃ st2, (denote (table ms k) m.body c { st with env := m.params.zip vs } = (.ok v, st2) ∨
        denote (table ms k) m.body c { st with env := m.params.zip vs } = (.error (.ret v), st2)) ∧
      st2.out = st.out ∧ st2.heap = st.heap)
    (hp : m.body.hasProcRet = false := by no_proc_ret) (hrest : m.rest = none := by no_rest) :
    table ms (k + 1) f vs c st = (.ok v, st) := by
  obtain ⟨st2, h | h, ho, hh⟩ := hb
  · exact table_call_pure st2 hf hl h ho hh hp
  · rw [table_call_ret hf hl h hp]
    cases st; cases st2; simp_all

/-- Range の要素についての繰り返しで、`j` 回目にブロックが（`break` 以外の失敗で）止まる形。`j` 回目より前は
各回のブロックが `a + i` を受け取って成功し、`I (i + 1)` を保つ。 -/
theorem blockLoop_range_stop {blk : List Value → St → Outcome Value} {a b : Int} {x : Bool}
    (I : Nat → St → Prop) {j : Nat} (hj : j < rangeLen a b x)
    (hstep : ∀ i, i < j → ∀ s, I i s → ∃ v s', blk [.int (a + i)] s = (.ok v, s') ∧ I (i + 1) s')
    (R : Error → St → Prop)
    (hstop : ∀ s, I j s → ∃ e s', blk [.int (a + j)] s = (.error e, s') ∧ R e s') :
    ∀ n i s, j - i < n → i ≤ j → I i s →
      ∃ e s', blockLoop blk (rangeNext a b x) i n s = (.error e, s') ∧ R e s' := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    by_cases hlt : i < j
    · obtain ⟨v, s1, h1, hI1⟩ := hstep i hlt s hI
      obtain ⟨e, s2, h2, hR⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
      exact ⟨e, s2, by simp [blockLoop, rangeNext_lt (show i < rangeLen a b x by omega), h1, h2], hR⟩
    · obtain rfl : i = j := by omega
      obtain ⟨e, s', h, hR⟩ := hstop s hI
      exact ⟨e, s', by simp [blockLoop, rangeNext_lt hj, h], hR⟩

/-- `(a..b).each { ... }` のブロックが `j` 回目に（`break` 以外の失敗、たとえば `return` で）止まるなら、
`each` も同じ失敗で止まる。 -/
theorem each_range_stop {blk : List Value → St → Outcome Value} {a b : Int} {x : Bool} {bound : Nat} {st : St}
    (I : Nat → St → Prop) {j : Nat} (hj : j < rangeLen a b x)
    (hstep : ∀ i, i < j → ∀ s, I i s → ∃ v s', blk [.int (a + i)] s = (.ok v, s') ∧ I (i + 1) s')
    (R : Error → St → Prop)
    (hstop : ∀ s, I j s → ∃ e s', blk [.int (a + j)] s = (.error e, s') ∧ (∀ v, e ≠ .brk v) ∧ R e s')
    (hbound : rangeLen a b x < bound) (h0 : I 0 st) :
    ∃ e s', blockSendO m blk bound (.range a b x) "each" [] st = (.error e, s') ∧ R e s' := by
  obtain ⟨e, s', h, hb, hR⟩ := blockLoop_range_stop I hj hstep (fun e s => (∀ v, e ≠ .brk v) ∧ R e s) hstop
    bound 0 st (by omega) (by omega) h0
  refine ⟨e, s', ?_, hR⟩
  simp only [blockSendO, h]
  cases e with
  | brk v => exact absurd rfl (hb v)
  | _ => rfl

attribute [rubym] returnM_run handleO_ret catchBrkO_ret

end SpinelSem
