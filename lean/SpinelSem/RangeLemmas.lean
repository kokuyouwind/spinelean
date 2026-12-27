import SpinelSem.LogicLemmas

namespace SpinelSem

/-!
# Range・範囲のパターン・until を使う仕様の証明のための補題

docs/decisions/2026-12-01-range-until.md。

- `rangeM` と Range のメソッド（`include?` など）を状態に当てた形
- `case` の範囲のパターンの照合: Integer の値 v と `lo..hi` は `lo ≤ v ∧ v ≤ hi`（`lo...hi` は `v < hi`）
- `(a..b).each { |i| ... }` の不変条件（`each_range_inv`）。配列の `each_arr_inv` と同じ形で、i 回目にブロックへ `a + i` を渡す
- `until c` は `harness/ast.rb` が `while !c` にするので、`whileM` の補題（`whileM_inv_eq`）がそのまま使える
-/

section Run
variable {c : Ctx} {st : St} {mode : IntMode} {m : IntMode}

theorem rangeM_run (x : Bool) (a b : Int) : rangeM x (.int a) (.int b) c st = (.ok (.range a b x), st) := rfl

/-- Range へのレシーバつきの呼び出しは組み込みのメソッド。 -/
theorem dispatch_range (call : Callee) (a b : Int) (x : Bool) (f : String) (vs : List Value) (hf : (f = "<=>") = False := by simp)
    [he : EnumBuiltin "Range" f false] (hn : rangeNArg f vs = false := by simp [rangeNArg])
    (hr : runtimeName f = false := by decide) :
    dispatch call (.range a b x) f vs c st = liftE st (evalSend c.mode (.range a b x) f vs) := by
  simp only [dispatch, dispatchO, primSendO, hf, he.ok, hn, hr, Bool.false_eq_true, Bool.or_self, ite_false]

/-- Range へのブロックつきの呼び出しは組み込みのメソッド（`each`・`map`）。 -/
theorem sendBlock_range (call : Callee) (a b : Int) (x : Bool) (f : String) (vs : List Value) (blk : Block)
    [he : EnumBuiltin "Range" f true] :
    sendBlock call (.range a b x) f vs blk c st =
      blockSendO c.mode (fun ws s => blk.run ws c s) c.fuel (.range a b x) f vs st := by
  simp only [sendBlock, blockDispatchO, pairBlockName_range, he.ok, Bool.false_eq_true, ite_false]

/-- `(lo..hi).include?(n)`（`lo...hi` も）。 -/
theorem evalSend_range_include (a b : Int) (x : Bool) (n : Int) :
    evalSend m (.range a b x) "include?" [.int n] =
      .ok (.bool (decide (a ≤ n) && (if x then decide (n < b) else decide (n ≤ b)))) := rfl

/-- `case` の範囲のパターン `lo..hi` と Integer の値（両端はモードの範囲に収まる）。 -/
theorem patsMatch_int_range_incl {lo hi : Int} (h1 : Fits m lo) (h2 : Fits m hi) (v : Int) (ps : List CasePat) :
    patsMatch m (.int v) (.range lo hi false :: ps) =
      if lo ≤ v ∧ v ≤ hi then .ok true else patsMatch m (.int v) ps := by
  simp only [patsMatch, CasePat.eval, evalLit_of_fits h1, evalLit_of_fits h2, caseEq, rangeCover]
  by_cases h : lo ≤ v ∧ v ≤ hi
  · simp [h, except_map_ok]
  · by_cases h' : lo ≤ v
    · have : ¬ v ≤ hi := fun hv => h ⟨h', hv⟩
      simp [h', this, except_map_ok]
    · simp [h', except_map_ok]

/-- `case` の範囲のパターン `lo...hi` と Integer の値。 -/
theorem patsMatch_int_range_excl {lo hi : Int} (h1 : Fits m lo) (h2 : Fits m hi) (v : Int) (ps : List CasePat) :
    patsMatch m (.int v) (.range lo hi true :: ps) =
      if lo ≤ v ∧ v < hi then .ok true else patsMatch m (.int v) ps := by
  simp only [patsMatch, CasePat.eval, evalLit_of_fits h1, evalLit_of_fits h2, caseEq, rangeCover]
  by_cases h : lo ≤ v ∧ v < hi
  · simp [h, except_map_ok]
  · by_cases h' : lo ≤ v
    · have : ¬ v < hi := fun hv => h ⟨h', hv⟩
      simp [h', this, except_map_ok]
    · simp [h', except_map_ok]

end Run

/-! ## `(a..b).each` の繰り返し -/

/-- Range `a..b`（`x` なら `a...b`）の要素の数。 -/
def rangeLen (a b : Int) (x : Bool) : Nat := if x then (b - a).toNat else (b - a + 1).toNat

theorem rangeNext_lt {a b : Int} {x : Bool} {i : Nat} (h : i < rangeLen a b x) (s : St) :
    rangeNext a b x i s = some (.int (a + i)) := by
  unfold rangeLen at h
  unfold rangeNext
  cases x <;> simp at h ⊢ <;> omega

theorem rangeNext_ge {a b : Int} {x : Bool} {i : Nat} (h : rangeLen a b x ≤ i) (s : St) :
    rangeNext a b x i s = none := by
  unfold rangeLen at h
  unfold rangeNext
  cases x <;> simp at h ⊢ <;> omega

/-- Range の要素についての繰り返しの不変条件。各回のブロックが `a + i` を受け取って成功し、`I (i + 1)` を保つなら、
繰り返しは `I (rangeLen a b x)` で終わる（残りの回数が上限より少ないこと）。 -/
theorem blockLoop_range_inv {blk : List Value → St → Outcome Value} {a b : Int} {x : Bool}
    (I : Nat → St → Prop)
    (hstep : ∀ i, i < rangeLen a b x → ∀ s, I i s → ∃ v s', blk [.int (a + i)] s = (.ok v, s') ∧ I (i + 1) s') :
    ∀ n i s, rangeLen a b x - i < n → i ≤ rangeLen a b x → I i s →
      ∃ ws s', blockLoop blk (rangeNext a b x) i n s = (.ok ws, s') ∧ I (rangeLen a b x) s' := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    by_cases hlt : i < rangeLen a b x
    · obtain ⟨v, s1, h1, hI1⟩ := hstep i hlt s hI
      obtain ⟨ws, s2, h2, hI2⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
      refine ⟨v :: ws, s2, ?_, hI2⟩
      simp [blockLoop, rangeNext_lt hlt, h1, h2]
    · have hi' : i = rangeLen a b x := by omega
      subst hi'
      exact ⟨[], s, by simp [blockLoop, rangeNext_ge (Nat.le_refl _)], hI⟩

/-- `(a..b).each { ... }`: 上の不変条件で、Range そのものを返す。 -/
theorem each_range_inv {blk : List Value → St → Outcome Value} {a b : Int} {x : Bool} {bound : Nat} {st : St}
    (I : Nat → St → Prop)
    (hstep : ∀ i, i < rangeLen a b x → ∀ s, I i s → ∃ v s', blk [.int (a + i)] s = (.ok v, s') ∧ I (i + 1) s')
    (hbound : rangeLen a b x < bound) (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.range a b x) "each" [] st = (.ok (.range a b x), s') ∧ I (rangeLen a b x) s' := by
  obtain ⟨ws, s', h, hI⟩ := blockLoop_range_inv I hstep bound 0 st (by omega) (by omega) h0
  exact ⟨s', by simp [blockSendO, h], hI⟩

/-- 本体が出力もヒープの書き換えもせずに値 `v` を返すなら（ローカル変数は書き換えてよい）、呼び出しは状態を変えずに `v` を返す。 -/
theorem table_call_pure' {ms : Methods} {k : Nat} {f : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st : St} {v : Value} (hf : ms.find? f = some m) (hl : m.params.length = vs.length)
    (hb : ∃ st2, denote (table ms k) m.body c { st with env := m.params.zip vs } = (.ok v, st2) ∧
      st2.out = st.out ∧ st2.heap = st.heap)
    (hp : m.body.hasProcRet = false := by no_proc_ret) (hrest : m.rest = none := by no_rest) :
    table ms (k + 1) f vs c st = (.ok v, st) := by
  obtain ⟨st2, h, ho, hh⟩ := hb
  exact table_call_pure st2 hf hl h ho hh hp

attribute [rubym] rangeM_run dispatch_range evalSend_range_include patsMatch_int_range_incl patsMatch_int_range_excl

end SpinelSem
