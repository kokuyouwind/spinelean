-- tests/spinelean_add/steps.rb を bin/spinelean add --by-spec したときにできるひな形を埋めた例（段階28）。
-- harness/spinelean_add_check.rb が Specs/SpineleanSteps.lean の「メソッドの仕様（ここから下は手で書き足す）」より下をこの内容に置き換え、
-- Lean が通ることと bin/spinelean specs が通ることを確かめる。1行目から3行目（このコメント）は置き換えるときに除く。

/-- `twice(s)` は `s + s` を返す（どちらのモードでも）。 -/
theorem «twice_call» (s : String) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "twice" [.str s] c st = (.ok (.str (s ++ s)), st) := by
  refine table_call_pure { st with env := [("s", .str s)] } (m := SpineleanSteps.«twice») rfl rfl ?_ rfl
  rw [SpineleanSteps.Code.«twice_eq»]
  simp [rubym, SpineleanSteps.Code.«twice», SpineleanSteps.«twice», binop_int]

/-- `big(n)` は `n * 4` を返す（Spinel モードでは `n * 4` が int64 に収まるとき）。 -/
theorem «big_call» (n : Int) (k : Nat) (c : Ctx) (h : Fits c.mode (n * 4)) (st : St) :
    table methods (k + 1) "big" [.int n] c st = (.ok (.int (n * 4)), st) := by
  refine table_call_pure { st with env := [("n", .int n)] } (m := SpineleanSteps.«big») rfl rfl ?_ rfl
  rw [SpineleanSteps.Code.«big_eq»]
  have h4 : Fits c.mode 4 := fits_of_nonneg (by omega) (by decide)
  simp [rubym, SpineleanSteps.Code.«big», SpineleanSteps.«big», binop_int, lit_run h4, evalBinOp_mul h]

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

/-- `puts big(2) + y` の中の呼び出し `big(2)` は、メソッドの仕様 `big_call` を状態 `st4` で使う
（文の仕様 `Step5` は、入れ子の呼び出しの文として `Call5_1` から自動で出る。段階31）。 -/
theorem call5_1 (m : IntMode) : Call5_1 m := by
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact big_call 2 k _ (fits_of_nonneg (by omega) (by decide)) st4

theorem program_output : ProgramOutput :=
  program_output_of_steps (step3_of_call call3) (step4_of_call call4) (step5_of_calls call5_1)
