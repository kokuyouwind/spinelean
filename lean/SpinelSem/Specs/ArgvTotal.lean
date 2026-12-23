import SpinelSem.ArgvLemmas
import SpinelSem.EnumLemmas
import SpinelSem.StringLemmas
import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArgvTotal

/-!
# tests/programs/argv_total.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArgvTotal.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArgvTotal.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArgvTotal.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArgvTotal

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/argv_total.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArgvTotal.program =
      { stdout := "0\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- 引数の文字列を `to_i` で読んだ整数（CRuby）。 -/
def toI (s : String) : Int := match strToI .cruby s with
  | .ok (.int n) => n
  | _ => 0

/-- `to_i` の合計。`total(xs)` は、文字列の配列なら何でも（ARGV でなくても）、読んだ整数の合計を返し、状態を変えない。 -/
theorem total_call (b k : Nat) (args : List String) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (args.map .str))
    (hi : ∀ s ∈ args, strToI c.mode s = .ok (.int (toI s)))
    (hs : ∀ i ≤ args.length, Fits c.mode ((args.map toI).take i).sum) (hfuel : args.length < c.fuel) :
    table [ArgvTotal.«total»] (k + 1) "total" [.ref "Array" b] c st = (.ok (.int (args.map toI).sum), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b)] }
  let g : Value → Value := fun v => match v with
    | .str s => .int (toI s)
    | _ => .nil
  have hb : ∀ v ∈ args.map Value.str,
      (blockM ["x"] ["x"] (do dispatch (table [ArgvTotal.«total»] k) (← var "x") "to_i" [])).run [v] c S = (.ok (g v), S) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    simp [S, g, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym, hi x hx]
  have hs' : ∀ i, Fits c.mode (0 + ((args.map toI).take i).sum) := by
    intro i
    rw [Int.zero_add]
    by_cases h : i ≤ args.length
    · exact hs i h
    · rw [List.take_of_length_le (by simp; omega)]
      simpa [List.take_of_length_le] using hs args.length (Nat.le_refl _)
  have hsum : sumInts c.mode (.int 0) ((args.map Value.str).map g) = .ok (.int (0 + (args.map toI).sum)) := by
    rw [show (args.map Value.str).map g = ints (args.map toI) by simp [ints, g]]
    exact sumInts_ints 0 _ hs'
  refine table_call_pure (m := ArgvTotal.«total») S rfl rfl ?_ rfl rfl
  rw [ArgvTotal.Code.«total_eq», ArgvTotal.Code.«total»]
  have hp : ArgvTotal.«total».params = ["xs"] := rfl
  simp only [hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left, Env.lookup_cons, ite_true, bindO_ok]
  rw [show ({ st with env := [("xs", Value.ref "Array" b)] } : St) = S from rfl, sendBlock_array,
    sum_arr_pure (st := S) (blk := fun ws s => Block.run _ ws c s) (g := g) ha hb (by simpa using hfuel) hsum]
  simp

/-! ### 任意の引数で起動したとき -/

/-- 引数の列についての前提: どの引数も `to_i` で読めて、途中までの合計がそのモードの Integer に収まる。
CRuby モードではいつも成り立つ（`argsOk_cruby`）。Spinel モードでは、値が int64 に収まらない引数（RangeError）と、
意味論の対象外の `0d` で始まる引数が外れる。 -/
def ArgsOk (m : IntMode) (args : List String) : Prop :=
  (∀ s ∈ args, strToI m s = .ok (.int (toI s))) ∧ ∀ i ≤ args.length, Fits m ((args.map toI).take i).sum

/-- CRuby では、どんな引数でも前提を満たす。 -/
theorem argsOk_cruby (args : List String) : ArgsOk .cruby args := by
  refine ⟨fun s _ => ?_, fun i _ => fits_cruby _⟩
  unfold toI strToI
  by_cases h : has0dPrefix (splitSign (s.toList.dropWhile isRubySpace)).2 <;> simp [h]

/-- 引数の列から決まる、プログラム全体の出力: 読んだ整数の合計と、引数の数。 -/
def argsOutput (_m : IntMode) (args : List String) : RunResult :=
  { stdout := s!"{(args.map toI).sum}\n{args.length}\n", error := none }

/-- **任意の引数での tests/programs/argv_total.rb 全体の出力**。 -/
theorem program_output_args : ProgramOutputArgs ArgvTotal.programWith ArgsOk argsOutput := by
  intro m args h
  refine program_output_of_top (D := 1) (ms := [ArgvTotal.«total»]) (fun k c st => ?_) ⟨args.length + 1, fun k hk => ?_⟩ (by simp [argsOutput])
  · rw [ArgvTotal.programWith, denoteTop_defn _ _ _ _ (by decide +kernel)]; rfl
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [RunResult.adjust_of_safe (.inl (by
    simp [ArgvTotal.programWith, Program.hasHandler, TopStmt.hasHandler, MethodDef.hasHandler, ArgvTotal.«total», Expr.hasHandler,
      Expr.hasHandlerList]))]
  have hw : Program.hasWhile (ArgvTotal.programWith args) = true := by
    simp [ArgvTotal.programWith, Program.hasWhile, TopStmt.hasWhile, ArgvTotal.«total», Expr.hasWhile]
  let c : Ctx := { mode := m, fuel := k + 1 }
  let S : St := { env := [], out := [], heap := argvHeap args }
  have e1 : denote (table [ArgvTotal.«total»] (k + 1)) (.puts [.call "total" [.const "ARGV"]]) c S = putsO [.int (args.map toI).sum] S := by
    have h1 := total_call 0 k args c S rfl h.1 h.2 (by simp [c]; omega)
    rw [denote_puts, denoteArgs_cons, denote_call, denoteArgs_cons, denote_argv (v := .ref "Array" 0) rfl, bindO_ok, denoteArgs_nil,
      bindO_ok, bindO_ok, h1]
    rfl
  have e2 : ∀ st : St, st.heap = argvHeap args →
      denote (table [ArgvTotal.«total»] (k + 1)) (.puts [.send (.const "ARGV") "size" []]) c st = putsO [.int args.length] st := by
    intro st hst
    have h2 := arr_size_run (mode := m) (a := 0) (ys := args.map .str) hst rfl
    rw [List.length_map] at h2
    rw [denote_puts, denoteArgs_cons, denote_argv_send (a := 0) "size" (by rw [hst]; rfl), h2]
    rfl
  rw [show (ArgvTotal.programWith args).drop 1 = [.expr (.seq (.constSet "ARGV" (.arr (args.map .str))) (.puts [.call "total" [.const "ARGV"]])),
      .expr (.puts [.send (.const "ARGV") "size" []])] from rfl, denoteTop_expr, denote_argvSet_seq, e1,
    show putsO [.int (args.map toI).sum] S = (.ok .nil, { S with out := [s!"{(args.map toI).sum}\n"] }) from rfl, bindO_ok,
    denoteTop_expr, e2 _ rfl]
  simp [denoteTop, toRunResult, St.stdout, hw, String.join, argsOutput, Value.isObj]
  exact String.append_assoc.symm

/-- 引数なしと、差分テストで使う引数は、前提を満たす。 -/
theorem args_ok_examples (m : IntMode) : ∀ args ∈ ([[], ["3", "-x"], ["-5", "1_000", "0x1f", "z9", ""]] : List (List String)), ArgsOk m args := by
  cases m
  · exact fun args _ => argsOk_cruby args
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ArgsOk]
    refine ⟨⟨by simp, ?_⟩, ⟨⟨rfl, rfl⟩, ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩ <;> intro i hi
    · obtain rfl : i = 0 := by simpa using hi
      exact fits_of_le (by decide) (by decide)
    · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
      all_goals exact fits_of_le (by decide +kernel) (by decide +kernel)
    · obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp at hi; omega
      all_goals exact fits_of_le (by decide +kernel) (by decide +kernel)

end SpinelSem.Specs.ArgvTotal
