-- tests/balas_add/calls.rb を bin/balas add --by-spec したときにできるひな形を埋めた例（段階27）。
-- harness/balas_add_check.rb が Specs/BalasCalls.lean の「メソッドの仕様（ここから下は手で書き足す）」より下をこの内容に置き換え、
-- Lean が通ることと bin/balas specs が通ることを確かめる。1行目から3行目（このコメント）は置き換えるときに除く。

/-- `twice(s)` は `s + s` を返す（どちらのモードでも）。 -/
theorem «twice_call» (s : String) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "twice" [.str s] c st = (.ok (.str (s ++ s)), st) := by
  refine table_call_pure { st with env := [("s", .str s)] } (m := BalasCalls.«twice») rfl rfl ?_ rfl
  rw [BalasCalls.Code.«twice_eq»]
  simp [rubym, BalasCalls.Code.«twice», BalasCalls.«twice», binop_run]

/-- `big(n)` は `n * 4` を返す（Spinel モードでは `n * 4` が int64 に収まるとき）。 -/
theorem «big_call» (n : Int) (k : Nat) (c : Ctx) (h : Fits c.mode (n * 4)) (st : St) :
    table methods (k + 1) "big" [.int n] c st = (.ok (.int (n * 4)), st) := by
  refine table_call_pure { st with env := [("n", .int n)] } (m := BalasCalls.«big») rfl rfl ?_ rfl
  rw [BalasCalls.Code.«big_eq»]
  have h4 : Fits c.mode 4 := fits_of_nonneg (by omega) (by decide)
  simp [rubym, BalasCalls.Code.«big», BalasCalls.«big», binop_run, lit_run h4, evalBinOp_mul h]

theorem call_specs (m : IntMode) : CallSpecs m := by
  refine ⟨1, fun k hk => ⟨fun st => ?_, fun st => ?_⟩⟩ <;> obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  · exact twice_call "ab" k _ st
  · exact big_call 5 k _ (fits_of_nonneg (by omega) (by decide)) st

theorem program_output : ProgramOutput := program_output_of_calls call_specs
