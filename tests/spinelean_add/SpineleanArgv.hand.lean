-- tests/spinelean_add/argv.rb を bin/spinelean add --argv したときにできるひな形を埋めた例。
-- harness/spinelean_add_check.rb が Specs/SpineleanArgv.lean の「メソッドの仕様（ここから下は手で書き足す）」より下をこの内容に置き換えて
-- 確かめる。1行目から3行目（このコメント）は置き換えるときに除く。
/-! ### 任意の引数で起動したとき -/

/-- 引数の列についての前提はない。 -/
def ArgsOk (_m : IntMode) (_args : List String) : Prop :=
  True

/-- 引数の列から決まる、プログラム全体の出力: 引数の数。 -/
def argsOutput (_m : IntMode) (args : List String) : RunResult :=
  { stdout := s!"{args.length}\n", error := none }

/-- **任意の引数での tests/spinelean_add/argv.rb 全体の出力**。 -/
theorem program_output_args : ProgramOutputArgs SpineleanArgv.programWith ArgsOk argsOutput := by
  intro m args _
  refine program_output_of_top (D := 0) (ms := []) (fun _ _ _ => rfl) ⟨0, fun k _ => ?_⟩ (by simp [argsOutput])
  rw [RunResult.adjust_of_safe (.inl (by
    simp [SpineleanArgv.programWith, Program.hasHandler, TopStmt.hasHandler, Expr.hasHandler, Expr.hasHandlerList]))]
  have h := arr_size_run (mode := m) (st := { env := [], out := [], heap := argvHeap args }) (a := 0) (ys := args.map .str) rfl rfl
  rw [List.drop_zero, SpineleanArgv.programWith, denoteTop_expr, denote_argvSet_seq, denote_puts, denoteArgs_cons,
    denote_argv_send (a := 0) "size" rfl, h]
  simp [denoteArgs_nil, denoteTop, toRunResult, St.stdout, String.join, argsOutput, puts, Value.isObj]
  rfl

/-- 引数なしと、差分テストで使う引数は、前提を満たす。 -/
theorem args_ok_examples (m : IntMode) :
    ∀ args ∈ ([[], ["a", "b\\n", "あ \"c\""]] : List (List String)), ArgsOk m args :=
  fun _ _ => trivial
