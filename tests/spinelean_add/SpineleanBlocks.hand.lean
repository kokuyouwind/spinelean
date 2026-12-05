-- tests/spinelean_add/blocks.rb を bin/spinelean add --by-spec したときにできるひな形を埋めた例（段階32）。
-- harness/spinelean_add_check.rb が Specs/SpineleanBlocks.lean の「メソッドの仕様（ここから下は手で書き足す）」より下をこの内容に置き換え、
-- Lean が通ることと bin/spinelean specs が通ることを確かめる。1行目から3行目（このコメント）は置き換えるときに除く。

/-- `pair(x)` は、新しい配列 `[x, x + 1]` をヒープの末尾に置いて返す（Spinel モードでは `x + 1` が int64 に収まるとき）。 -/
theorem «pair_call» (x : Int) (k : Nat) (c : Ctx) (h : Fits c.mode (x + 1)) (st : St) :
    table methods (k + 1) "pair" [.int x] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr [.int x, .int (x + 1)]] }) := by
  have hb : denote (table methods k) SpineleanBlocks.«pair».body c { st with env := [("x", .int x)] } =
      (.ok (.ref "Array" st.heap.length),
        { st with env := [("x", .int x)], heap := st.heap ++ [.arr [.int x, .int (x + 1)]] }) := by
    rw [SpineleanBlocks.Code.«pair_eq»]
    simp [rubym, SpineleanBlocks.Code.«pair», var_run, binop_int, evalBinOp_add h, arrLit, allocO]
  rw [table_call rfl rfl hb]

/-- 1 番目の文の呼び出し `pair(3)` は、メソッドの仕様 `pair_call` を状態 `st0` で使う。 -/
theorem call1_1 (m : IntMode) : Call1_1 m :=
  ⟨1, fun k hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact pair_call 3 k _ (fits_of_nonneg (by omega) (by decide)) st0⟩

/-! 残りの呼び出しは、メソッドの本体も、`&` で渡した Proc の本体も繰り返しを含まず、ほかのメソッドを呼ばないので、
深さ `k` を呼び出しの段数（2）だけ大きくとれば、具体的な状態の上の計算（`rfl`）で示せる。
繰り返しや再帰を含むメソッドなら、`lean/SpinelSem/Specs/ClosureCounter.lean` の `apply_each_run` のように、
受け取った Proc の呼び出しの仕様を仮定に取る形でメソッドの仕様を書いて使う。 -/

theorem call4_1 (m : IntMode) : Call4_1 m := by
  cases m <;> exact ⟨2, fun k hk => by obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩; rfl⟩

theorem call5_1 (m : IntMode) : Call5_1 m := by
  cases m <;> exact ⟨2, fun k hk => by obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩; rfl⟩

theorem call6_1 (m : IntMode) : Call6_1 m := by
  cases m <;> exact ⟨1, fun k hk => by obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; rfl⟩

theorem call6_2 (m : IntMode) : Call6_2 m := by
  cases m <;> exact ⟨2, fun k hk => by obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩; rfl⟩

theorem program_output : ProgramOutput :=
  program_output_of_steps (step1_of_calls call1_1) (step4_of_calls call4_1) (step5_of_calls call5_1) (step6_of_calls call6_1 call6_2)
