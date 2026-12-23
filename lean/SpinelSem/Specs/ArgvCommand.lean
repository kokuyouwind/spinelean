import SpinelSem.ArgvLemmas
import SpinelSem.HeapLemmas
import SpinelSem.StringLemmas
import SpinelSem.BuiltinLemmas
import SpinelSem.ShiftUniqLemmas
import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArgvCommand

/-!
# tests/programs/argv_command.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArgvCommand.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArgvCommand.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArgvCommand.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArgvCommand

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/argv_command.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArgvCommand.program =
      { stdout := "usage: argv_command [-c] WORD...\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-! ### 任意の引数で起動したとき -/

/-- 引数の列についての前提はない。 -/
def ArgsOk (_m : IntMode) (_args : List String) : Prop :=
  True

/-- `puts` が文字列 `s` を出す1行。`s` が改行で終わっていれば、改行を足さない。 -/
def line (s : String) : String :=
  if s.toList.getLast? = some '\n' then s else s ++ "\n"

/-- 引数の列から決まる、プログラム全体の出力: 引数なしなら使い方、1つ目が `-c` なら残りの引数の数、ほかは引数を1行ずつ。 -/
def argsOutput (_m : IntMode) (args : List String) : RunResult :=
  { stdout := match args with
      | [] => "usage: argv_command [-c] WORD...\n"
      | "-c" :: rest => s!"{rest.length}\n"
      | args => String.join (args.map line),
    error := none }

theorem putsLine_line (s : String) : (Value.str s).putsLine ++ "\n" = line s := by
  simp only [Value.putsLine, line]
  split
  · next h =>
    obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.1 h
    rw [← String.toList_inj]
    simp [ht]
  · rfl

/-- 引数を1行ずつ出すループ。`ARGV` は変えない。 -/
theorem each_puts (call : Callee) (args : List String) (c : Ctx) (hfuel : args.length < c.fuel) :
    sendBlock call (.ref "Array" 0) "each" [] (blockM ["a"] ["a"] (do puts [← var "a"])) c { env := [], out := [], heap := argvHeap args } =
      (.ok (.ref "Array" 0), { env := [], out := (args.map line).reverse, heap := argvHeap args }) := by
  let S : Nat → St := fun i => { env := [], out := ((args.take i).map line).reverse, heap := argvHeap args }
  let blk : List Value → St → Outcome Value := fun ws s => (blockM ["a"] ["a"] (do puts [← var "a"])).run ws c s
  have hstep : ∀ i (hi : i < (args.map Value.str).length) (s : St), s = S i → ∃ v s',
      blk [(args.map Value.str)[i]] s = (.ok v, s') ∧ s' = S (i + 1) := by
    intro i hi s hs
    subst hs
    simp only [List.length_map] at hi
    refine ⟨.nil, S (i + 1), ?_, rfl⟩
    simp [List.lookup, blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, puts, Value.isObj,
      putsLine_line]
    rw [List.take_succ_eq_append_getElem (by simpa using hi)]
    simp
  obtain ⟨s', h, hs'⟩ := each_arr_inv (mode := c.mode) (blk := blk) (ys := args.map Value.str) (bound := c.fuel) (st := S 0) (b := 0)
    (fun i s => s = S i) (fun i s hs => by subst hs; rfl) hstep (by simpa using hfuel) rfl
  rw [sendBlock_array]
  have : S (args.map Value.str).length = { env := [], out := (args.map line).reverse, heap := argvHeap args } := by simp [S, List.take_of_length_le]
  rw [← this, ← hs']
  exact h

/-- **任意の引数での tests/programs/argv_command.rb 全体の出力**。 -/
theorem program_output_args : ProgramOutputArgs ArgvCommand.programWith ArgsOk argsOutput := by
  intro m args _
  refine program_output_of_top (D := 0) (ms := []) (fun _ _ _ => rfl) ⟨args.length + 1, fun k hk => ?_⟩ (by simp [argsOutput])
  rw [RunResult.adjust_of_safe (.inl (by
    simp [ArgvCommand.programWith, Program.hasHandler, TopStmt.hasHandler, Expr.hasHandler, Expr.hasHandlerList]))]
  rw [List.drop_zero, ArgvCommand.programWith, denoteTop_expr, denote_argvSet_seq]
  have hP : ∀ (call : Callee) (c : Ctx) (xs : List String) (s : String), denote call (.puts [.str s]) c { env := [], out := [], heap := argvHeap xs } =
      (.ok .nil, { env := [], out := [line s], heap := argvHeap xs }) := by
    intro call c xs s
    simp [denote_puts, denoteArgs_cons, denoteArgs_nil, denote_str, evalStr, liftE_ok, puts, Value.isObj, putsLine_line]
  let c : Ctx := { mode := m, fuel := k }
  let S : List String → St := fun xs => { env := [], out := [], heap := argvHeap xs }
  have hE := fun call xs => denote_argv_send (call := call) (c := c) (st := S xs) (a := 0) "empty?" rfl
  have hF := fun call xs => denote_argv_send (call := call) (c := c) (st := S xs) (a := 0) "first" rfl
  have hS := fun call xs => denote_argv_send (call := call) (c := c) (st := S xs) (a := 0) "shift" rfl
  have hN := fun call xs => denote_argv_send (call := call) (c := c) (st := S xs) (a := 0) "size" rfl
  match args with
  | [] =>
    rw [denote_ite, hE, arr_empty_run (ys := []) rfl rfl, bindO_ok]
    simp only [List.isEmpty_nil, Value.truthy, ite_true, hP, S]
    simp [denoteTop, toRunResult, St.stdout, String.join, argsOutput, line]
  | x :: rest =>
    rw [denote_ite, hE, arr_empty_run (ys := (x :: rest).map .str) rfl rfl, bindO_ok]
    have hC : denote (table [] k) (.binop .eq (.send (.const "ARGV") "first" []) (.str "-c")) c (S (x :: rest)) =
        (.ok (.bool (decide (x = "-c"))), S (x :: rest)) := by
      rw [denote_binop, hF, arr_first_run (ys := (x :: rest).map .str) rfl rfl, bindO_ok]
      exact (binop_str .eq x (.str "-c")).trans (by simp [strDeref, evalBinOp_eq_str, liftE_ok])
    rw [show (if (Value.bool ((x :: rest).map Value.str).isEmpty).truthy then _ else _) = _ from ite_eq_right (by simp [Value.truthy]),
      denote_ite, hC, bindO_ok]
    by_cases hx : x = "-c"
    · subst hx
      have h1 : denote (table [] k) (.send (.const "ARGV") "shift" []) c (S ("-c" :: rest)) = (.ok (.str "-c"), S rest) :=
        (hS _ _).trans (arr_shift_run (xs := .str "-c" :: rest.map .str) rfl)
      rw [ite_eq_left (by simp [Value.truthy]), denote_seq, h1, bindO_ok, denote_puts, denoteArgs_cons, hN,
        arr_size_run (ys := rest.map .str) rfl rfl]
      simp [denoteArgs_nil, denoteTop, toRunResult, St.stdout, String.join, argsOutput, puts, Value.isObj, S]
      rfl
    · rw [ite_eq_right (by simp [Value.truthy, hx])]
      have hB : denote (table [] k) (.sendBlock (.const "ARGV") "each" [] ["a"] ["a"] (.puts [.var "a"])) c (S (x :: rest)) =
          (.ok (.ref "Array" 0), { S (x :: rest) with out := ((x :: rest).map line).reverse }) := by
        rw [denote_sendBlock, denote_argv (v := .ref "Array" 0) rfl, bindO_ok, denoteArgs_nil, bindO_ok]
        exact each_puts (table [] k) (x :: rest) c (by simp only [c]; omega)
      rw [show ({ mode := m, fuel := k } : Ctx) = c from rfl, hB, bindO_ok]
      have ho : argsOutput m (x :: rest) = { stdout := String.join ((x :: rest).map line), error := none } := by
        simp only [argsOutput]
        split <;> simp_all
      rw [ho]
      simp [denoteTop, toRunResult, St.stdout, S]

/-- 引数なしと、差分テストで使う引数は、前提を満たす。 -/
theorem args_ok_examples (m : IntMode) : ∀ args ∈ ([[], ["-c"], ["-c", "a", "b c", "-c"], ["あ", "", "-c", "a\\n"]] : List (List String)), ArgsOk m args :=
  fun _ _ => trivial

end SpinelSem.Specs.ArgvCommand
