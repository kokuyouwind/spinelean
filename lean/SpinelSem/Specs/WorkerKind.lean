import SpinelSem.HeapLemmas
import SpinelSem.InputLemmas
import SpinelSem.SpecSupport
import SpinelSem.FromRuby.WorkerKind

/-!
# tests/programs/worker_kind.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`WorkerKind.Code.<メソッド名>`）と、
それが評価器と一致すること（`WorkerKind.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/WorkerKind.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.WorkerKind

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/worker_kind.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel WorkerKind.program =
      { stdout := "fork\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
`RUBY_ENGINE` は、動かす処理系で値が変わる。読む前の書き換え（docs/decisions/2026-12-27-core-calls.md）は、これを外から渡す文字列の列の
先頭として読む。その値が何であっても出力が決まることを、処理系の名前を決めずに示す。
-/

/-- 処理系の名前から選ぶしくみ。 -/
def kind (engine : String) : String :=
  if engine = "jruby" then "thread" else "fork"

/-- **`worker(engine)` は `kind engine` を返し、状態を変えない。** -/
theorem worker_call (engine : String) (k : Nat) (c : Ctx) (st : St) :
    table [WorkerKind.«worker»] (k + 1) "worker" [.str engine] c st = (.ok (.str (kind engine)), st) := by
  refine table_call_pure (m := WorkerKind.«worker») { st with env := [("engine", .str engine)] } rfl rfl ?_ rfl
  rw [WorkerKind.Code.«worker_eq», WorkerKind.Code.«worker»]
  by_cases h : engine = "jruby" <;> simp [kind, h, WorkerKind.«worker», rubym, Env.lookup_cons, RubyM.ite_run]

/-! ### 任意の入力で起動したとき -/

/-- 処理系の名前（`RUBY_ENGINE`）が渡されている。どんな名前でもよく、残りの版などは渡されていなくてもよい。 -/
def InputOk (_m : IntMode) (i : ProgramInput) : Prop :=
  i.ruby ≠ []

/-- 処理系の名前だけから決まる、プログラム全体の出力。 -/
def inputOutput (_m : IntMode) (i : ProgramInput) : RunResult :=
  { stdout := kind (i.ruby.headD "") ++ "\n", error := none }

/-- `RUBY_ENGINE` を置いた後の状態。 -/
def ready (engine : String) (rest : List String) : St :=
  { env := [], out := [], heap := [.arr ((engine :: rest).map .str), .const "$%ruby" (.ref "Array" 0), .const "RUBY_ENGINE" (.str engine)] }

/-- 書き換えが先頭に置いた `RUBY_ENGINE = …` の右辺までの式。 -/
abbrev setEngine : Expr :=
  .constSet "RUBY_ENGINE" (.send .nil "%conv"
    [.str "%freeze_q", .orOp (.send (.const "$%ruby") "[]" [.int 0]) (.send .nil "%oom:RUBY_ENGINE without the name of the Ruby" [])])

/-- 外から渡された列を `$%ruby` に置いた後の状態。 -/
def given (engine : String) (rest : List String) : St :=
  { env := [], out := [], heap := [.arr ((engine :: rest).map .str), .const "$%ruby" (.ref "Array" 0)] }

/-- 渡された列の先頭が `RUBY_ENGINE` になる。 -/
theorem setEngine_run (m : IntMode) (k n : Nat) (engine : String) (rest : List String) :
    denote (table [] (k + 1)) setEngine { mode := m, fuel := n } (given engine rest) = (.ok (.str engine), ready engine rest) := by
  have h : denote (table [] (k + 1)) (.send (.const "$%ruby") "[]" [.int 0]) { mode := m, fuel := n } (given engine rest) =
      (.ok (.str engine), given engine rest) := by
    rw [denote_send, denote_const_of (v := .ref "Array" 0) rfl, bindO_ok, denoteArgs_cons, denote_int,
      show liftE (given engine rest) (evalLit m 0) = (.ok (.int 0), given engine rest) from by cases m <;> rfl, bindO_ok, denoteArgs_nil,
      bindO_ok, bindO_ok]
    change dispatch (table [] (k + 1)) (.ref "Array" 0) "[]" [.int 0] { mode := m, fuel := n } (given engine rest) = _
    rw [dispatch_array, arr_index_lit_run (ys := .str engine :: rest.map .str) rfl rfl]
    simp [arrIndex, normIndex, show (0 : Int) < rest.length + 1 by omega]
  rw [setEngine, denote_constSet, denote_send, denote_nil, bindO_ok, denoteArgs_cons, denote_str,
    show evalStr "%freeze_q" = .ok (.str "%freeze_q") from rfl, liftE_ok, bindO_ok, denoteArgs_cons, denote_orOp, h, bindO_ok,
    show (Value.str engine).truthy = true from rfl]
  cases m <;> rfl

/-- **任意の入力での tests/programs/worker_kind.rb 全体の出力**。 -/
theorem program_output_input : ProgramOutputInput WorkerKind.programWith InputOk inputOutput := by
  intro m i h
  obtain ⟨engine, rest, he⟩ : ∃ e r, i.ruby = e :: r := List.exists_cons_of_ne_nil h
  refine program_output_of_top (D := 0) (ms := []) (fun k c st => rfl) ⟨1, fun k hk => ?_⟩ (by simp [inputOutput])
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [RunResult.adjust_of_safe (.inl (by
    simp [WorkerKind.programWith, Program.hasHandler, TopStmt.hasHandler, MethodDef.hasHandler, WorkerKind.«worker», Expr.hasHandler,
      Expr.hasHandlerList]))]
  have h0 : denote (table [] (k + 1)) (.seq (.constSet "$%ruby" (.arr (i.ruby.map .str))) setEngine)
      { mode := m, fuel := k + 1 } { env := [], out := [] } = (.ok (.str engine), ready engine rest) := by
    rw [denote_strsSet_seq _ _ _ rfl, he]
    exact setEngine_run m k (k + 1) engine rest
  rw [List.drop_zero, WorkerKind.programWith, denoteTop_expr, h0, bindO_ok, denoteTop_defn _ _ _ _ (by decide +kernel), denoteTop_expr, denote_puts,
    denoteArgs_cons, denote_call, denoteArgs_cons, denote_const_of (v := .str engine) rfl, bindO_ok, denoteArgs_nil, bindO_ok, bindO_ok, worker_call]
  have hl : (Value.str (kind engine)).putsLine = kind engine := by
    by_cases h : engine = "jruby" <;> simp [kind, h] <;> decide +kernel
  simp [denoteArgs_nil, denoteTop, toRunResult, St.stdout, String.join, inputOutput, puts, Value.isObj, hl, he, ready]

/-- 何も渡さないときと、差分テストで使う入力は、前提を満たす。 -/
theorem input_ok_examples (m : IntMode) : ∀ i ∈ ([{ ruby := ["ruby", "4.0.4"] }, { ruby := ["jruby", "3.4.0"] }] : List ProgramInput), InputOk m i := by
  simp [InputOk]

end SpinelSem.Specs.WorkerKind
