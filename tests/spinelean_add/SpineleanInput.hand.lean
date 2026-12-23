-- tests/spinelean_add/input.rb を bin/spinelean add --input したときにできるひな形を埋めた例。
-- harness/spinelean_add_check.rb が Specs/SpineleanInput.lean の「メソッドの仕様（ここから下は手で書き足す）」より下をこの内容に置き換えて
-- 確かめる。1行目から3行目（このコメント）は置き換えるときに除く。
/-! ### 任意の入力で起動したとき -/

/-- 入力についての前提はない。 -/
def InputOk (_m : IntMode) (_i : ProgramInput) : Prop :=
  True

/-- 入力から決まる、プログラム全体の出力: 環境変数 `DEBUG` があるか。 -/
def inputOutput (_m : IntMode) (i : ProgramInput) : RunResult :=
  { stdout := s!"{(envGet i.env "DEBUG").isSome}\n", error := none }

/-- **任意の入力での tests/spinelean_add/input.rb 全体の出力**。 -/
theorem program_output_input : ProgramOutputInput SpineleanInput.programWith InputOk inputOutput := by
  intro m i _
  refine program_output_of_top (D := 0) (ms := []) (fun _ _ _ => rfl) ⟨0, fun k _ => ?_⟩ (by simp [inputOutput])
  rw [RunResult.adjust_of_safe (.inl (by
    simp [SpineleanInput.programWith, Program.hasHandler, TopStmt.hasHandler, Expr.hasHandler, Expr.hasHandlerList]))]
  rw [List.drop_zero, SpineleanInput.programWith, denoteTop_expr, denote_envSet_seq _ _ rfl, denote_puts, denoteArgs_cons,
    denote_const_hash (a := 0) (vs := [.str "DEBUG"]) "key?" rfl rfl, env_key_run rfl]
  cases h : envGet i.env "DEBUG" <;>
    simp [denoteArgs_nil, denoteTop, toRunResult, St.stdout, String.join, inputOutput, puts, Value.isObj, h] <;> rfl

/-- 入力なしと、差分テストで使う入力は、前提を満たす。 -/
theorem input_ok_examples (m : IntMode) :
    ∀ i ∈ ([{}, { stdin := "a\n", env := [("LC_ALL", "C.UTF-8"), ("DEBUG", "")] }] : List ProgramInput), InputOk m i :=
  fun _ _ => trivial
