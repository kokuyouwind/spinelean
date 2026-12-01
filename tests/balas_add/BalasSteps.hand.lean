-- tests/balas_add/steps.rb を bin/balas add --by-spec したときにできるひな形を埋めた例（段階28）。
-- harness/balas_add_check.rb が Specs/BalasSteps.lean の「メソッドの仕様（ここから下は手で書き足す）」より下をこの内容に置き換え、
-- Lean が通ることと bin/balas specs が通ることを確かめる。1行目から3行目（このコメント）は置き換えるときに除く。

/-- `twice(s)` は `s + s` を返す（どちらのモードでも）。 -/
theorem «twice_call» (s : String) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "twice" [.str s] c st = (.ok (.str (s ++ s)), st) := by
  refine table_call_pure { st with env := [("s", .str s)] } (m := BalasSteps.«twice») rfl rfl ?_ rfl
  rw [BalasSteps.Code.«twice_eq»]
  simp [rubym, BalasSteps.Code.«twice», BalasSteps.«twice», binop_run]

/-- `big(n)` は `n * 4` を返す（Spinel モードでは `n * 4` が int64 に収まるとき）。 -/
theorem «big_call» (n : Int) (k : Nat) (c : Ctx) (h : Fits c.mode (n * 4)) (st : St) :
    table methods (k + 1) "big" [.int n] c st = (.ok (.int (n * 4)), st) := by
  refine table_call_pure { st with env := [("n", .int n)] } (m := BalasSteps.«big») rfl rfl ?_ rfl
  rw [BalasSteps.Code.«big_eq»]
  have h4 : Fits c.mode 4 := fits_of_nonneg (by omega) (by decide)
  simp [rubym, BalasSteps.Code.«big», BalasSteps.«big», binop_run, lit_run h4, evalBinOp_mul h]

/-- `y = big(5)` の呼び出しは、メソッドの仕様 `big_call` を状態 `st2` で使う。 -/
theorem call3 (m : IntMode) : Call3 m := by
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact big_call 5 k _ (fits_of_nonneg (by omega) (by decide)) st2

/-- `puts twice("ab")` の呼び出しは、メソッドの仕様 `twice_call` を状態 `st3` で使う。 -/
theorem call4 (m : IntMode) : Call4 m := by
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact twice_call "ab" k _ st3

/-- `puts big(2) + y` は、文を計算して、途中の呼び出しにメソッドの仕様 `big_call` を使う。 -/
theorem step5 (m : IntMode) : Step5 m := by
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h2 : Fits m 2 := fits_of_nonneg (by omega) (by decide)
  have h8 : Fits m (2 * 4) := fits_of_nonneg (by omega) (by decide)
  have e28 : evalBinOp m .add (.int 8) (.int 20) = .ok (.int 28) :=
    evalBinOp_add (fits_of_nonneg (by omega) (by decide))
  simp only [denote_puts, denoteArgs_cons, denoteArgs_nil, denote_binop, denote_call, denote_int, denote_var,
    evalLit_of_fits h2, liftE_ok, bindO_ok, big_call 2 k { mode := m, fuel := k + 1 } h8]
  simp [st4, st5, Env.lookup, e28, puts]
  rfl

theorem program_output : ProgramOutput :=
  program_output_of_steps (step3_of_call call3) (step4_of_call call4) step5
